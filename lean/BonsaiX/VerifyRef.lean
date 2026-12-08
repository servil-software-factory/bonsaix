import BonsaiX.Params

/-!
# Self-Contained Pure-Lean 4 Reference Verifier for BonsaiX (`PID = 0x61`)

Implements:
1. Standard RFC 7693 BLAKE2s-256 (unkeyed + keyed 1-block midstate)
2. Standard RFC 7693 BLAKE2b-512 (keyed streaming + keyed 1-block midstate)
3. Complete normative `BonsaiX` (`PID = 0x61`) `Verify` (`verify0x61`)
4. Universal fail-closed header theorems (`verify0x61_rejects_bad_vk_len`,
   `verify0x61_rejects_bad_sig_len`, `verify0x61_rejects_noncanonical_ctrW`)

Zero external dependencies, zero `sorry`, zero custom axioms.
-/

namespace BonsaiX.VerifyRef

def b2Sigma : Array (Array Nat) := #[
  #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
  #[14,10,4,8,9,15,13,6,1,12,0,2,11,7,5,3],
  #[11,8,12,0,5,2,15,13,10,14,3,6,7,1,9,4],
  #[7,9,3,1,13,12,11,14,2,6,5,10,4,0,15,8],
  #[9,0,5,7,2,4,10,15,14,1,11,12,6,8,3,13],
  #[2,12,6,10,0,11,8,3,4,13,7,5,15,14,1,9],
  #[12,5,1,15,14,13,4,10,0,7,6,3,9,2,8,11],
  #[13,11,7,14,12,1,3,9,5,0,15,4,8,6,2,10],
  #[6,15,14,9,11,3,0,8,12,2,13,7,1,4,10,5],
  #[10,2,8,4,7,6,1,5,15,11,9,14,3,12,13,0],
  #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
  #[14,10,4,8,9,15,13,6,1,12,0,2,11,7,5,3]
]

def b2sIV : Array UInt32 := #[
  0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
  0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19
]

def b2bIV : Array UInt64 := #[
  0x6A09E667F3BCC908, 0xBB67AE8584CAA73B, 0x3C6EF372FE94F82B, 0xA54FF53A5F1D36F1,
  0x510E527FADE682D1, 0x9B05688C2B3E6C1F, 0x1F83D9ABFB41BD6B, 0x5BE0CD19137E2179
]

@[inline] def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] def rotr64 (x : UInt64) (n : UInt64) : UInt64 :=
  (x >>> n) ||| (x <<< (64 - n))

def readU16LE (b : ByteArray) (off : Nat) : Nat :=
  (b.get! off).toNat + (b.get! (off + 1)).toNat * 256

def readU32LE (b : ByteArray) (off : Nat) : Nat :=
  (b.get! off).toNat +
  (b.get! (off + 1)).toNat * 256 +
  (b.get! (off + 2)).toNat * 65536 +
  (b.get! (off + 3)).toNat * 16777216

def readU32LEW (b : ByteArray) (off : Nat) : UInt32 :=
  (b.get! off).toUInt32 |||
  ((b.get! (off + 1)).toUInt32 <<< 8) |||
  ((b.get! (off + 2)).toUInt32 <<< 16) |||
  ((b.get! (off + 3)).toUInt32 <<< 24)

def readU64LEW (b : ByteArray) (off : Nat) : UInt64 :=
  (readU32LEW b off).toUInt64 ||| ((readU32LEW b (off + 4)).toUInt64 <<< 32)

def pushU32LE (ba : ByteArray) (w : UInt32) : ByteArray :=
  (((ba.push (w &&& 0xFF).toUInt8).push ((w >>> 8) &&& 0xFF).toUInt8).push
    ((w >>> 16) &&& 0xFF).toUInt8).push ((w >>> 24) &&& 0xFF).toUInt8

def pushU64LE (ba : ByteArray) (w : UInt64) : ByteArray :=
  pushU32LE (pushU32LE ba w.toUInt32) (w >>> 32).toUInt32

def words32ToBytes (ws : Array UInt32) (nBytes : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 32
  for w in ws do
    out := pushU32LE out w
  return out.extract 0 nBytes

def words64ToBytes (ws : Array UInt64) (nBytes : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 64
  for w in ws do
    out := pushU64LE out w
  return out.extract 0 nBytes

def padBlock (data : ByteArray) (blkSize : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity blkSize
  for i in [:blkSize] do
    out := out.push (if i < data.size then data.get! i else 0)
  return out

/-! ## RFC 7693 BLAKE2s-256 -/

def g32 (v : Array UInt32) (a b c d : Nat) (x y : UInt32) : Array UInt32 :=
  let va := v[a]! + v[b]! + x
  let vd := rotr32 (v[d]! ^^^ va) 16
  let vc := v[c]! + vd
  let vb := rotr32 (v[b]! ^^^ vc) 12
  let va := va + vb + y
  let vd := rotr32 (vd ^^^ va) 8
  let vc := vc + vd
  let vb := rotr32 (vb ^^^ vc) 7
  (((v.set! a va).set! b vb).set! c vc).set! d vd

def b2sCompress (h : Array UInt32) (blk : ByteArray) (t : UInt64) (last : Bool) : Array UInt32 := Id.run do
  let mut v : Array UInt32 := Array.mkEmpty 16
  for i in [:8] do v := v.push h[i]!
  for i in [:8] do v := v.push b2sIV[i]!
  v := v.set! 12 (v[12]! ^^^ t.toUInt32)
  v := v.set! 13 (v[13]! ^^^ (t >>> 32).toUInt32)
  if last then v := v.set! 14 (~~~v[14]!)
  let mut m : Array UInt32 := Array.mkEmpty 16
  for i in [:16] do m := m.push (readU32LEW blk (4 * i))
  for r in [:10] do
    let s := b2Sigma[r]!
    v := g32 v 0 4 8 12  m[s[0]!]!  m[s[1]!]!
    v := g32 v 1 5 9 13  m[s[2]!]!  m[s[3]!]!
    v := g32 v 2 6 10 14 m[s[4]!]!  m[s[5]!]!
    v := g32 v 3 7 11 15 m[s[6]!]!  m[s[7]!]!
    v := g32 v 0 5 10 15 m[s[8]!]!  m[s[9]!]!
    v := g32 v 1 6 11 12 m[s[10]!]! m[s[11]!]!
    v := g32 v 2 7 8 13  m[s[12]!]! m[s[13]!]!
    v := g32 v 3 4 9 14  m[s[14]!]! m[s[15]!]!
  let mut out := h
  for i in [:8] do out := out.set! i (h[i]! ^^^ v[i]! ^^^ v[i + 8]!)
  return out

def b2sMidstate (key : ByteArray) : Array UInt32 :=
  let h0 := b2sIV.set! 0 (b2sIV[0]! ^^^ 0x01012020)
  b2sCompress h0 (padBlock key 64) 64 false

def b2sKeyedOne (mid : Array UInt32) (tw : ByteArray) (inp : ByteArray) (outLen : Nat) : ByteArray :=
  let blk := padBlock (tw ++ inp) 64
  let h := b2sCompress mid blk (64 + 16 + inp.size).toUInt64 true
  words32ToBytes h outLen

def b2sUnkeyed (msg : ByteArray) : ByteArray := Id.run do
  let mut h := b2sIV.set! 0 (b2sIV[0]! ^^^ 0x01010020)
  let mut pos := 0
  while msg.size - pos > 64 do
    h := b2sCompress h (msg.extract pos (pos + 64)) (pos + 64).toUInt64 false
    pos := pos + 64
  let tail := padBlock (msg.extract pos msg.size) 64
  h := b2sCompress h tail msg.size.toUInt64 true
  return words32ToBytes h 32

/-! ## RFC 7693 BLAKE2b-512 -/

def g64 (v : Array UInt64) (a b c d : Nat) (x y : UInt64) : Array UInt64 :=
  let va := v[a]! + v[b]! + x
  let vd := rotr64 (v[d]! ^^^ va) 32
  let vc := v[c]! + vd
  let vb := rotr64 (v[b]! ^^^ vc) 24
  let va := va + vb + y
  let vd := rotr64 (vd ^^^ va) 16
  let vc := vc + vd
  let vb := rotr64 (vb ^^^ vc) 63
  (((v.set! a va).set! b vb).set! c vc).set! d vd

def b2bCompress (h : Array UInt64) (blk : ByteArray) (t : UInt64) (last : Bool) : Array UInt64 := Id.run do
  let mut v : Array UInt64 := Array.mkEmpty 16
  for i in [:8] do v := v.push h[i]!
  for i in [:8] do v := v.push b2bIV[i]!
  v := v.set! 12 (v[12]! ^^^ t)
  if last then v := v.set! 14 (~~~v[14]!)
  let mut m : Array UInt64 := Array.mkEmpty 16
  for i in [:16] do m := m.push (readU64LEW blk (8 * i))
  for r in [:12] do
    let s := b2Sigma[r]!
    v := g64 v 0 4 8 12  m[s[0]!]!  m[s[1]!]!
    v := g64 v 1 5 9 13  m[s[2]!]!  m[s[3]!]!
    v := g64 v 2 6 10 14 m[s[4]!]!  m[s[5]!]!
    v := g64 v 3 7 11 15 m[s[6]!]!  m[s[7]!]!
    v := g64 v 0 5 10 15 m[s[8]!]!  m[s[9]!]!
    v := g64 v 1 6 11 12 m[s[10]!]! m[s[11]!]!
    v := g64 v 2 7 8 13  m[s[12]!]! m[s[13]!]!
    v := g64 v 3 4 9 14  m[s[14]!]! m[s[15]!]!
  let mut out := h
  for i in [:8] do out := out.set! i (h[i]! ^^^ v[i]! ^^^ v[i + 8]!)
  return out

def b2bMidstate (key : ByteArray) (outLen : UInt64) : Array UInt64 :=
  let h0 := b2bIV.set! 0 (b2bIV[0]! ^^^ (0x01012000 ||| outLen))
  b2bCompress h0 (padBlock key 128) 128 false

def b2bKeyedOne (mid : Array UInt64) (tw : ByteArray) (inp : ByteArray) (outLen : Nat) : ByteArray :=
  let blk := padBlock (tw ++ inp) 128
  let h := b2bCompress mid blk (128 + 16 + inp.size).toUInt64 true
  words64ToBytes h outLen

def b2bKeyedMsg (key : ByteArray) (msg : ByteArray) : ByteArray := Id.run do
  let mut h := b2bMidstate key 32
  let mut pos := 0
  while msg.size - pos > 128 do
    h := b2bCompress h (msg.extract pos (pos + 128)) (128 + pos + 128).toUInt64 false
    pos := pos + 128
  let tail := padBlock (msg.extract pos msg.size) 128
  h := b2bCompress h tail (128 + msg.size).toUInt64 true
  return words64ToBytes h 32

def b2bUnkeyed (msg : ByteArray) : ByteArray := Id.run do
  let mut h := b2bIV.set! 0 (b2bIV[0]! ^^^ 0x01010040)
  let mut pos := 0
  while msg.size - pos > 128 do
    h := b2bCompress h (msg.extract pos (pos + 128)) (pos + 128).toUInt64 false
    pos := pos + 128
  let tail := padBlock (msg.extract pos msg.size) 128
  h := b2bCompress h tail msg.size.toUInt64 true
  return words64ToBytes h 64

/-! ## BonsaiX (`PID = 0x61`) Tweak Serialization & Normative Verifier -/

def packTwBytes (tw : Nat) : ByteArray :=
  let lo : UInt64 := (tw % 2^64).toUInt64
  let hi : UInt64 := (tw / 2^64).toUInt64
  pushU64LE (pushU64LE (ByteArray.emptyWithCapacity 16) lo) hi

def expandPub (pkSeed : ByteArray) : ByteArray :=
  pkSeed ++ "BonsaiX-160".toUTF8 ++ ByteArray.mk #[0x61]

def foldWotsOtk (midPb : Array UInt64) (l gi : Nat) (pks : Array ByteArray) : ByteArray := Id.run do
  let mut lvl1 : Array ByteArray := Array.mkEmpty 16
  for q in [:16] do
    let blk := pks[5*q]! ++ pks[5*q+1]! ++ pks[5*q+2]! ++ pks[5*q+3]! ++ pks[5*q+4]!
    lvl1 := lvl1.push (b2bKeyedOne midPb (packTwBytes (tw_WOTS_OTK l gi 0 q)) blk 20)
  let mut lvl2 : Array ByteArray := Array.mkEmpty 4
  for q in [:4] do
    let blk := lvl1[4*q]! ++ lvl1[4*q+1]! ++ lvl1[4*q+2]! ++ lvl1[4*q+3]!
    lvl2 := lvl2.push (b2bKeyedOne midPb (packTwBytes (tw_WOTS_OTK l gi 1 q)) blk 20)
  let top := lvl2[0]! ++ lvl2[1]! ++ lvl2[2]! ++ lvl2[3]!
  return b2bKeyedOne midPb (packTwBytes (tw_WOTS_OTK l gi 2 0)) top 20

def foldForsCommit (midPb : Array UInt64) (j : Nat) (roots : Array ByteArray) : ByteArray := Id.run do
  let mut lvl1 : Array ByteArray := Array.mkEmpty 4
  for q in [:4] do
    let blk := roots[4*q]! ++ roots[4*q+1]! ++ roots[4*q+2]! ++ roots[4*q+3]!
    lvl1 := lvl1.push (b2bKeyedOne midPb (packTwBytes (tw_H_COMMIT j 0 q)) blk 20)
  let top := lvl1[0]! ++ lvl1[1]! ++ lvl1[2]! ++ lvl1[3]!
  return b2bKeyedOne midPb (packTwBytes (tw_H_COMMIT j 1 0)) top 20

def verify0x61Core (vk : ByteArray) (msg : ByteArray) (sig : ByteArray) : Bool := Id.run do
  let pkSeed := vk.extract 0 20
  let pkRoot := vk.extract 20 40
  let keyP := expandPub pkSeed
  let midPs := b2sMidstate keyP
  let midPb := b2bMidstate keyP 20
  let kv := b2sKeyedOne midPs (packTwBytes tw_KV) pkRoot 32
  let midKv := b2sMidstate kv

  let salt := sig.extract 0 32
  let ctrF := readU32LE sig 32
  let ctrW : Array Nat := #[readU32LE sig 36, readU32LE sig 40, readU32LE sig 44]

  let k1 := b2sKeyedOne midKv (packTwBytes tw_K1) salt 32
  let mu := b2bKeyedMsg k1 msg
  let x0 := b2sKeyedOne midKv (packTwBytes (tw_H_SUBSET ctrF)) mu 32
  if (readU16LE x0 4 &&& 0x3FFF) != 0 then return false

  let j := readU32LE x0 0
  let mut forsIdx : Array Nat := Array.mkEmpty 16
  for m in [:16] do
    let bit := m * 10
    let byte := 8 + (bit >>> 3)
    let sh := bit &&& 7
    let v := (readU16LE x0 byte >>> sh) &&& 0x3FF
    forsIdx := forsIdx.push v

  -- Checkpoints: [val0, rootL0, rootL1, topMid]
  let mut ckpt : Array ByteArray := Array.mkEmpty 4
  for i in [:4] do
    ckpt := ckpt.push (sig.extract (48 + 20*i) (48 + 20*(i+1)))

  -- 1. 16 FORS leaves
  let mut fNodes : Array ByteArray := Array.mkEmpty 16
  for m in [:16] do
    let raw := sig.extract (128 + 20*m) (128 + 20*(m+1))
    let g := m * 1024 + forsIdx[m]!
    fNodes := fNodes.push (b2sKeyedOne midPs (packTwBytes (tw_FORS_LEAF j g)) raw 20)

  -- 2. 3 WOTS+C layers (L = 80, Σ = 92)
  let gis : Array Nat := #[j, j >>> 8, j >>> 16]
  let mut htLanes : Array ByteArray := Array.mkEmpty 4
  for l in [:3] do
    let dig := b2sKeyedOne midPs (packTwBytes (tw_H_WOTS l gis[l]! ctrW[l]!)) ckpt[l]! 20
    let mut digits : Array Nat := Array.mkEmpty 80
    let mut dsum := 0
    for i in [:20] do
      let b := (dig.get! i).toNat
      let d0 := b &&& 3
      let d1 := (b >>> 2) &&& 3
      let d2 := (b >>> 4) &&& 3
      let d3 := (b >>> 6) &&& 3
      digits := (((digits.push d0).push d1).push d2).push d3
      dsum := dsum + d0 + d1 + d2 + d3
    if dsum != 92 then return false
    let mut pks : Array ByteArray := Array.mkEmpty 80
    for c in [:80] do
      let off := 448 + (l * 80 + c) * 20
      let mut cur := sig.extract off (off + 20)
      let startStep := 3 - digits[c]!
      for s in [startStep:3] do
        cur := b2sKeyedOne midPs (packTwBytes (tw_WOTS_CHAIN l gis[l]! c s)) cur 20
      pks := pks.push cur
    htLanes := htLanes.push (foldWotsOtk midPb l gis[l]! pks)
  htLanes := htLanes.push ckpt[3]!

  -- 3. Interleaved Merkle waves (10 FORS waves + 8 hypertree waves)
  let tr0 := j >>> 8
  let k0 := j &&& 0xFF
  let tr1 := j >>> 16
  let k1i := (j >>> 8) &&& 0xFF
  let k2 := j >>> 16
  let idxs : Array Nat := #[k0, k1i, k2, k2 >>> 8]
  let mut pos := 5248
  for w in [:10] do
    let h := w + 1
    for m in [:16] do
      let sib := sig.extract pos (pos + 20)
      pos := pos + 20
      let xm := forsIdx[m]!
      let pair := if ((xm >>> w) &&& 1) != 0 then sib ++ fNodes[m]! else fNodes[m]! ++ sib
      let u := (m <<< (10 - h)) + (xm >>> h)
      fNodes := fNodes.set! m (b2sKeyedOne midPs (packTwBytes (tw_FORS_NODE j h u)) pair 20)
    if w < 8 then
      let twHt : Array Nat := #[
        tw_HT_NODE 0 tr0 h (k0 >>> h),
        tw_HT_NODE 1 tr1 h (k1i >>> h),
        tw_HT_NODE 2 0 h (k2 >>> h),
        tw_HT_NODE 2 0 (9 + w) (k2 >>> (9 + w))
      ]
      for r in [:4] do
        let sib := sig.extract pos (pos + 20)
        pos := pos + 20
        let pair := if ((idxs[r]! >>> w) &&& 1) != 0 then sib ++ htLanes[r]! else htLanes[r]! ++ sib
        htLanes := htLanes.set! r (b2sKeyedOne midPs (packTwBytes twHt[r]!) pair 20)

  let val0 := foldForsCommit midPb j fNodes
  return val0 == ckpt[0]! &&
         htLanes[0]! == ckpt[1]! &&
         htLanes[1]! == ckpt[2]! &&
         htLanes[2]! == ckpt[3]! &&
         htLanes[3]! == pkRoot

/-- Normative `BonsaiX` (`PID = 0x61`) verifier with explicit fail-closed header guards. -/
def verify0x61 (vk : ByteArray) (msg : ByteArray) (sig : ByteArray) : Bool :=
  if vk.size ≠ 40 then false
  else if sig.size ≠ 9088 then false
  else if readU32LE sig 36 ≥ 2^21 ∨ readU32LE sig 40 ≥ 2^21 ∨ readU32LE sig 44 ≥ 2^21 then false
  else verify0x61Core vk msg sig

/-- Universal fail-closed guard: any verifying key with `vk.size ≠ 40` is rejected. -/
theorem verify0x61_rejects_bad_vk_len (vk msg sig : ByteArray) (h : vk.size ≠ 40) :
    verify0x61 vk msg sig = false := by
  simp [verify0x61, h]

/-- Universal fail-closed guard: any signature with `sig.size ≠ 9088` is rejected. -/
theorem verify0x61_rejects_bad_sig_len (vk msg sig : ByteArray) (h : sig.size ≠ 9088) :
    verify0x61 vk msg sig = false := by
  unfold verify0x61
  by_cases hvk : vk.size ≠ 40 <;> simp [hvk, h]

/-- Universal SUF-CMA canonicality guard: any signature with `ctr_w[l] ≥ 2^21` is rejected. -/
theorem verify0x61_rejects_noncanonical_ctrW (vk msg sig : ByteArray)
    (h : readU32LE sig 36 ≥ 2^21 ∨ readU32LE sig 40 ≥ 2^21 ∨ readU32LE sig 44 ≥ 2^21) :
    verify0x61 vk msg sig = false := by
  unfold verify0x61
  by_cases hvk : vk.size ≠ 40
  · simp [hvk]
  · by_cases hsig : sig.size ≠ 9088
    · simp [hvk, hsig]
    · simp [hvk, hsig, h]

end BonsaiX.VerifyRef
