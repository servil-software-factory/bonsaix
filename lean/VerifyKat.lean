import BonsaiX.VerifyRef

open BonsaiX.VerifyRef

def hexVal (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then 10 + c.toNat - 'a'.toNat
  else if 'A' ≤ c && c ≤ 'F' then 10 + c.toNat - 'A'.toNat
  else 0

def hexToBytes (s : String) : ByteArray := Id.run do
  let cs := s.toList.toArray
  let n := cs.size / 2
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    let hi := hexVal cs[2*i]!
    let lo := hexVal cs[2*i + 1]!
    out := out.push ((hi * 16 + lo).toUInt8)
  return out

def bytesToHex (b : ByteArray) : String := Id.run do
  let hex := "0123456789abcdef".toList.toArray
  let mut chars : Array Char := Array.mkEmpty (2 * b.size)
  for i in [:b.size] do
    let v := (b.get! i).toNat
    chars := chars.push hex[v >>> 4]!
    chars := chars.push hex[v &&& 0xF]!
  return String.ofList chars.toList

def extractJsonStrings (s : String) (key : String) : Array String := Id.run do
  let pat := s!"\"{key}\": \""
  let mut out : Array String := #[]
  let parts := s.splitOn pat
  for i in [1:parts.length] do
    let rest := parts[i]!
    let val := (rest.splitOn "\"").head!
    out := out.push val
  return out

def flipByte (b : ByteArray) (off : Nat) : ByteArray :=
  b.set! off ((b.get! off) ^^^ 1)

def main : IO UInt32 := do
  -- 1. RFC 7693 BLAKE2s-256("abc") and BLAKE2b-512("abc") self-tests
  let got2s := bytesToHex (b2sUnkeyed "abc".toUTF8)
  let exp2s := "508c5e8c327c14e2e1a72ba34eeb452f37458b209ed63a294d999b4c86675982"
  if got2s != exp2s then
    IO.eprintln s!"FAIL: BLAKE2s(\"abc\") got {got2s}, expected {exp2s}"
    return 1
  IO.println "RFC 7693 BLAKE2s-256(\"abc\") pure-Lean reference: PASS"

  let got2b := bytesToHex (b2bUnkeyed "abc".toUTF8)
  let exp2b :=
    "ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d1" ++
    "7d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923"
  if got2b != exp2b then
    IO.eprintln s!"FAIL: BLAKE2b(\"abc\") got {got2b}, expected {exp2b}"
    return 1
  IO.println "RFC 7693 BLAKE2b-512(\"abc\") pure-Lean reference: PASS"

  -- 2. Verify all official BonsaiX (0x61) E2E KATs + 16 negative bit-flip & wrong-message cases
  let json ← IO.FS.readFile "../bonsaix_0x61_kat.json"
  let vks := extractJsonStrings json "pk_hex"
  let msgs := extractJsonStrings json "msg_hex"
  let sigs := extractJsonStrings json "sig_hex"
  let sigHashes := extractJsonStrings json "sig_b2s_hex"
  if vks.size == 0 || sigs.size != msgs.size then
    IO.eprintln "FAIL: malformed bonsaix_0x61_kat.json"
    return 1

  let vk := hexToBytes vks[0]!
  let negOffsets : Array Nat := #[0, 32, 36, 48, 128, 448, 5248, 9087]
  let mut negCount := 0
  for idx in [:sigs.size] do
    let msg := hexToBytes msgs[idx]!
    let sig := hexToBytes sigs[idx]!
    let gotHash := bytesToHex (b2sUnkeyed sig)
    if gotHash != sigHashes[idx]! then
      IO.eprintln s!"FAIL: KAT {idx} sig_b2s mismatch"
      return 1
    if !verify0x61 vk msg sig then
      IO.eprintln s!"FAIL: KAT {idx} valid signature rejected!"
      return 1
    IO.println s!"KAT {idx} (msg_len={msg.size} B, sig_len={sig.size} B): PASS"
    for off in negOffsets do
      if verify0x61 vk msg (flipByte sig off) then
        IO.eprintln s!"FAIL: KAT {idx} mutated byte {off} accepted!"
        return 1
      negCount := negCount + 1
    if verify0x61 vk (msg ++ ByteArray.mk #[0x42]) sig then
      IO.eprintln s!"FAIL: KAT {idx} wrong message accepted!"
      return 1
    negCount := negCount + 1

  IO.println s!"All {sigs.size} official BonsaiX 0x61 E2E KATs + {negCount} negative tests PASSED in pure Lean 4!"
  return 0
