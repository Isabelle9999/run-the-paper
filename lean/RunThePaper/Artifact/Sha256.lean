/-!
# SHA-256

The hash of FIPS 180-4, section 6.2, over the UTF-8 bytes of a string, as 64 lowercase hex
digits: the same digest Python's `hashlib.sha256` gives, so a clause's quote hash can be
recomputed from its quote anywhere.
-/

namespace RunThePaper.Artifact.Sha256

/-- the round constants, section 4.2.2 -/
def k : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- the initial hash value, section 5.3.3 -/
def init : Array UInt32 :=
  #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- rotate right by `n` bits -/
def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- the message padded to a multiple of 64 bytes, section 5.1.1 -/
def pad (m : ByteArray) : ByteArray := Id.run do
  let mut b := m.push 0x80
  for _ in [0:(119 - m.size % 64) % 64] do
    b := b.push 0
  let bits := m.size * 8
  for i in [0:8] do
    b := b.push (bits >>> (8 * (7 - i))).toUInt8
  return b

/-- the big-endian word at a byte offset -/
def word (b : ByteArray) (i : Nat) : UInt32 :=
  (b.get! i).toUInt32 <<< 24 ||| (b.get! (i + 1)).toUInt32 <<< 16 |||
    (b.get! (i + 2)).toUInt32 <<< 8 ||| (b.get! (i + 3)).toUInt32

/-- one block of 64 bytes at an offset into the hash value, section 6.2.2 -/
def block (h : Array UInt32) (b : ByteArray) (off : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := #[]
  for t in [0:16] do
    w := w.push (word b (off + 4 * t))
  for t in [16:64] do
    let s0 := rotr w[t - 15]! 7 ^^^ rotr w[t - 15]! 18 ^^^ (w[t - 15]! >>> 3)
    let s1 := rotr w[t - 2]! 17 ^^^ rotr w[t - 2]! 19 ^^^ (w[t - 2]! >>> 10)
    w := w.push (w[t - 16]! + s0 + w[t - 7]! + s1)
  let mut v := h
  for t in [0:64] do
    let (a, b', c, d, e, f, g, hh) := (v[0]!, v[1]!, v[2]!, v[3]!, v[4]!, v[5]!, v[6]!, v[7]!)
    let t1 := hh + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + ((e &&& f) ^^^ (~~~e &&& g)) + k[t]! + w[t]!
    let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& b') ^^^ (a &&& c) ^^^ (b' &&& c))
    v := #[t1 + t2, a, b', c, d + t1, e, f, g]
  return (h.zip v).map fun (x, y) => x + y

/-- a word as eight lowercase hex digits -/
def hex (x : UInt32) : String :=
  let s := String.ofList (Nat.toDigits 16 x.toNat)
  "".pushn '0' (8 - s.length) ++ s

/-- the SHA-256 digest of a string's UTF-8 bytes, in hex -/
def digest (s : String) : String := Id.run do
  let b := pad s.toUTF8
  let mut h := init
  for i in [0:b.size / 64] do
    h := block h b (64 * i)
  return String.join (h.toList.map hex)

end RunThePaper.Artifact.Sha256
