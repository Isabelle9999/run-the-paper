/-!
# SHA-256

The hash of FIPS 180-4 over the UTF-8 bytes of a string, as 64 lowercase hex digits: the same digest
Python's `hashlib.sha256` gives, so a clause's quote hash can be recomputed from its quote anywhere.
The functions compute it on `UInt32` words. `Spec` states the standard's definitions on 32-bit
vectors as it writes them: the functions of section 4.1.2 with rotation as `BitVec.rotateRight`, the
padding of section 5.1.1 as a property of the padded message with its length a big-endian number,
the parsing of section 5.2.1 as a property of the blocks, each word of the message schedule as the
big-endian number of its four bytes and the rest as their recurrence, and the rounds of section
6.2.2 with their `T₁` and `T₂`. `digest_eq` proves the digest is the hash value those definitions
give, written in hex. The proofs do not cover the constants `k` and `init`, which are the standard's
tables as it prints them, the UTF-8 encoding, which is `String.toUTF8`, or the hex digits, which are
`Nat.toDigits`; the checks module pins the digests of the standard's examples. A message of `2 ^ 64`
bits or more, which the standard does not hash, has its length taken modulo `2 ^ 64`.
-/

namespace RunThePaper.Artifact.Sha256

/-- the round constants, section 4.2.2 -/
def k : List UInt32 := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- the initial hash value, section 5.3.3 -/
def init : List UInt32 :=
  [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- rotate right by `n` bits -/
def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- `Ch` -/
def ch (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (~~~x &&& z)

/-- `Maj` -/
def maj (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- `Σ₀` -/
def bigSigma0 (x : UInt32) : UInt32 := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22

/-- `Σ₁` -/
def bigSigma1 (x : UInt32) : UInt32 := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25

/-- `σ₀` -/
def sigma0 (x : UInt32) : UInt32 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)

/-- `σ₁` -/
def sigma1 (x : UInt32) : UInt32 := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)

/-- the number of zero bytes the padding puts between the `0x80` byte and the length -/
def zeros (n : Nat) : Nat := (119 - n % 64) % 64

/-- a number's low 64 bits as eight bytes -/
def be64 (n : Nat) : List UInt8 := (List.range 8).map fun i => (n >>> (8 * (7 - i))).toUInt8

/-- the message padded to a multiple of 64 bytes -/
def pad (m : List UInt8) : List UInt8 :=
  m ++ 0x80 :: List.replicate (zeros m.length) 0 ++ be64 (8 * m.length)

/-- the word of the four bytes at a byte offset -/
def word (b : List UInt8) (i : Nat) : UInt32 :=
  (b.getD i 0).toUInt32 <<< 24 ||| (b.getD (i + 1) 0).toUInt32 <<< 16 |||
    (b.getD (i + 2) 0).toUInt32 <<< 8 ||| (b.getD (i + 3) 0).toUInt32

/-- one more word of the message schedule, after the words `w` -/
def next (w : List UInt32) : List UInt32 :=
  let t := w.length
  w ++ [sigma1 (w.getD (t - 2) 0) + w.getD (t - 7) 0 + sigma0 (w.getD (t - 15) 0) + w.getD (t - 16) 0]

/-- the 64 words of the message schedule of a block -/
def schedule (b : List UInt8) : List UInt32 :=
  (List.range 48).foldl (fun w _ => next w) ((List.range 16).map fun t => word b (4 * t))

/-- one round of the compression -/
def round (v : List UInt32) (kt wt : UInt32) : List UInt32 :=
  let (a, b, c, d) := (v.getD 0 0, v.getD 1 0, v.getD 2 0, v.getD 3 0)
  let (e, f, g, h) := (v.getD 4 0, v.getD 5 0, v.getD 6 0, v.getD 7 0)
  let t1 := h + bigSigma1 e + ch e f g + kt + wt
  let t2 := bigSigma0 a + maj a b c
  [t1 + t2, a, b, c, d + t1, e, f, g]

/-- the hash value after one block -/
def block (h : List UInt32) (b : List UInt8) : List UInt32 :=
  let v := (k.zip (schedule b)).foldl (fun v (kt, wt) => round v kt wt) h
  (h.zip v).map fun (x, y) => x + y

/-- the message's 64-byte blocks -/
def blocks (b : List UInt8) : List (List UInt8) :=
  (List.range (b.length / 64)).map fun i => (b.drop (64 * i)).take 64

/-- a word as eight lowercase hex digits -/
def hex (x : UInt32) : String :=
  let s := String.ofList (Nat.toDigits 16 x.toNat)
  "".pushn '0' (8 - s.length) ++ s

/-- the SHA-256 digest of a string's UTF-8 bytes, in hex -/
def digest (s : String) : String :=
  String.join (((blocks (pad s.toUTF8.toList)).foldl block init).map hex)

namespace Spec

/-- `ROTR^n`, section 3.2 -/
def rotr (n : Nat) (x : BitVec 32) : BitVec 32 := x.rotateRight n

/-- `Ch`, section 4.1.2 -/
def ch (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (~~~x &&& z)

/-- `Maj`, section 4.1.2 -/
def maj (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- `Σ₀`, section 4.1.2 -/
def bigSigma0 (x : BitVec 32) : BitVec 32 := rotr 2 x ^^^ rotr 13 x ^^^ rotr 22 x

/-- `Σ₁`, section 4.1.2 -/
def bigSigma1 (x : BitVec 32) : BitVec 32 := rotr 6 x ^^^ rotr 11 x ^^^ rotr 25 x

/-- `σ₀`, section 4.1.2 -/
def sigma0 (x : BitVec 32) : BitVec 32 := rotr 7 x ^^^ rotr 18 x ^^^ x >>> 3

/-- `σ₁`, section 4.1.2 -/
def sigma1 (x : BitVec 32) : BitVec 32 := rotr 17 x ^^^ rotr 19 x ^^^ x >>> 10

/-- bytes as one big-endian number -/
def beNat : List UInt8 → Nat
  | [] => 0
  | x :: xs => x.toNat * 256 ^ xs.length + beNat xs

/-- the padded message as section 5.1.1 states it: the message, a `1` bit as the byte `0x80`, the
fewest zero bytes that leave 8 bytes to a multiple of 64, and the message's length in bits as a
64-bit big-endian number -/
def Padded (m p : List UInt8) : Prop :=
  ∃ z l, p = m ++ 0x80 :: List.replicate z 0 ++ l ∧ (m.length + 1 + z) % 64 = 56 ∧ z < 64 ∧
    l.length = 8 ∧ beNat l = 8 * m.length % 2 ^ 64

/-- the padded message parsed into blocks of 64 bytes, section 5.2.1 -/
def Parsed (p : List UInt8) (bs : List (List UInt8)) : Prop :=
  bs.flatten = p ∧ ∀ b ∈ bs, b.length = 64

/-- the message schedule's word `t` of a block, `t < 16`: its four bytes `4 t` to `4 t + 3` as a
big-endian number, section 5.2.1 -/
def word (b : List UInt8) (t : Nat) : BitVec 32 := BitVec.ofNat 32 (beNat ((b.drop (4 * t)).take 4))

/-- the message schedule word `t` of a block, section 6.2.2, step 1 -/
def w (b : List UInt8) (t : Nat) : BitVec 32 :=
  if t < 16 then word b t
  else sigma1 (w b (t - 2)) + w b (t - 7) + sigma0 (w b (t - 15)) + w b (t - 16)
termination_by t
decreasing_by all_goals omega

/-- one round, section 6.2.2, step 3: the working variables `a` to `h` before and after -/
def round (v : List (BitVec 32)) (kt wt : BitVec 32) : List (BitVec 32) :=
  let (a, b, c, d) := (v.getD 0 0, v.getD 1 0, v.getD 2 0, v.getD 3 0)
  let (e, f, g, h) := (v.getD 4 0, v.getD 5 0, v.getD 6 0, v.getD 7 0)
  let t1 := h + bigSigma1 e + ch e f g + kt + wt
  let t2 := bigSigma0 a + maj a b c
  [t1 + t2, a, b, c, d + t1, e, f, g]

/-- the hash value after one block as section 6.2.2 writes it: 64 rounds, round `t` with `K_t` and
the schedule's `W_t`, then each word added to the one before the block -/
def compress (h : List (BitVec 32)) (b : List UInt8) : List (BitVec 32) :=
  let v := (List.range 64).foldl (fun v t => round v (k.getD t 0).toBitVec (w b t)) h
  (h.zip v).map fun (x, y) => x + y

end Spec

/-- rotation is `ROTR` -/
theorem rotr_eq (x n : UInt32) (h : 0 < n.toNat) (h' : n.toNat < 32) :
    (rotr x n).toBitVec = Spec.rotr n.toNat x.toBitVec := by
  have e : (32 - n).toNat = 32 - n.toNat := by
    rw [UInt32.toNat_sub_of_le] <;> simp_all [UInt32.le_iff_toNat_le]; omega
  rw [rotr, Spec.rotr, BitVec.rotateRight_def, UInt32.toBitVec_or, UInt32.toBitVec_shiftRight,
    UInt32.toBitVec_shiftLeft]
  simp only [BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', UInt32.toNat_toBitVec, BitVec.toNat_umod, e]
  simp [Nat.mod_eq_of_lt h']
  congr 2
  omega

/-- info: 'RunThePaper.Artifact.Sha256.rotr_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rotr_eq

/-- `Ch` is the standard's -/
theorem ch_eq (x y z : UInt32) : (ch x y z).toBitVec = Spec.ch x.toBitVec y.toBitVec z.toBitVec := by
  simp [ch, Spec.ch]

/-- info: 'RunThePaper.Artifact.Sha256.ch_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ch_eq

/-- `Maj` is the standard's -/
theorem maj_eq (x y z : UInt32) :
    (maj x y z).toBitVec = Spec.maj x.toBitVec y.toBitVec z.toBitVec := by
  simp [maj, Spec.maj]

/-- info: 'RunThePaper.Artifact.Sha256.maj_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms maj_eq

/-- `Σ₀` is the standard's -/
theorem bigSigma0_eq (x : UInt32) : (bigSigma0 x).toBitVec = Spec.bigSigma0 x.toBitVec := by
  simp only [bigSigma0, Spec.bigSigma0, UInt32.toBitVec_xor]
  rw [rotr_eq _ _ (by decide) (by decide), rotr_eq _ _ (by decide) (by decide),
    rotr_eq _ _ (by decide) (by decide)]
  rfl

/-- info: 'RunThePaper.Artifact.Sha256.bigSigma0_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bigSigma0_eq

/-- `Σ₁` is the standard's -/
theorem bigSigma1_eq (x : UInt32) : (bigSigma1 x).toBitVec = Spec.bigSigma1 x.toBitVec := by
  simp only [bigSigma1, Spec.bigSigma1, UInt32.toBitVec_xor]
  rw [rotr_eq _ _ (by decide) (by decide), rotr_eq _ _ (by decide) (by decide),
    rotr_eq _ _ (by decide) (by decide)]
  rfl

/-- info: 'RunThePaper.Artifact.Sha256.bigSigma1_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bigSigma1_eq

/-- `σ₀` is the standard's -/
theorem sigma0_eq (x : UInt32) : (sigma0 x).toBitVec = Spec.sigma0 x.toBitVec := by
  simp only [sigma0, Spec.sigma0, UInt32.toBitVec_xor, UInt32.toBitVec_shiftRight]
  rw [rotr_eq _ _ (by decide) (by decide), rotr_eq _ _ (by decide) (by decide)]
  simp [BitVec.ushiftRight_eq']

/-- info: 'RunThePaper.Artifact.Sha256.sigma0_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sigma0_eq

/-- `σ₁` is the standard's -/
theorem sigma1_eq (x : UInt32) : (sigma1 x).toBitVec = Spec.sigma1 x.toBitVec := by
  simp only [sigma1, Spec.sigma1, UInt32.toBitVec_xor, UInt32.toBitVec_shiftRight]
  rw [rotr_eq _ _ (by decide) (by decide), rotr_eq _ _ (by decide) (by decide)]
  simp [BitVec.ushiftRight_eq']

/-- info: 'RunThePaper.Artifact.Sha256.sigma1_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sigma1_eq

/-- an entry of a mapped list, with the mapped default -/
theorem getD_map {α β : Type} (f : α → β) (l : List α) (i : Nat) (d : α) :
    (l.map f).getD i (f d) = f (l.getD i d) := by
  simp [List.getD_eq_getElem?_getD]

/-- info: 'RunThePaper.Artifact.Sha256.getD_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms getD_map

/-- a round is the standard's -/
theorem round_eq (v : List UInt32) (kt wt : UInt32) :
    (round v kt wt).map UInt32.toBitVec =
      Spec.round (v.map UInt32.toBitVec) kt.toBitVec wt.toBitVec := by
  simp only [round, Spec.round, getD_map, List.map_cons, List.map_nil, UInt32.toBitVec_add, ch_eq,
    maj_eq, bigSigma0_eq, bigSigma1_eq]
  rfl

/-- info: 'RunThePaper.Artifact.Sha256.round_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms round_eq

/-- a big-endian number is below `256` to its number of bytes -/
theorem beNat_lt : ∀ l : List UInt8, Spec.beNat l < 256 ^ l.length
  | [] => by simp [Spec.beNat]
  | x :: xs => by
    have := beNat_lt xs
    have := x.toNat_lt
    simp only [Spec.beNat, List.length_cons, Nat.pow_succ]
    calc x.toNat * 256 ^ xs.length + Spec.beNat xs
        < x.toNat * 256 ^ xs.length + 256 ^ xs.length := by omega
      _ = (x.toNat + 1) * 256 ^ xs.length := by rw [Nat.succ_mul]
      _ ≤ 256 * 256 ^ xs.length := Nat.mul_le_mul_right _ (by omega)
      _ = 256 ^ xs.length * 256 := Nat.mul_comm _ _

/-- info: 'RunThePaper.Artifact.Sha256.beNat_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms beNat_lt

/-- bytes of one length are the same when their big-endian numbers are -/
theorem beNat_inj : ∀ {l l' : List UInt8}, l.length = l'.length → Spec.beNat l = Spec.beNat l' →
    l = l'
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, he => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [Spec.beNat, hl] at he
    have hx := beNat_lt xs
    have hy := beNat_lt ys
    rw [hl] at hx
    have hp : 0 < 256 ^ ys.length := Nat.pow_pos (by decide)
    have e1 := congrArg (· / 256 ^ ys.length) he
    have e2 := congrArg (· % 256 ^ ys.length) he
    simp only [Nat.add_comm (_ * _), Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hx,
      Nat.div_eq_of_lt hy, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
      Nat.zero_add] at e1 e2
    rw [show x = y from UInt8.toNat_inj.mp e1, beNat_inj hl e2]

/-- info: 'RunThePaper.Artifact.Sha256.beNat_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms beNat_inj

/-- `be64` is the low 64 bits of a number as eight big-endian bytes -/
theorem be64_spec (n : Nat) : (be64 n).length = 8 ∧ Spec.beNat (be64 n) = n % 2 ^ 64 := by
  refine ⟨by simp [be64], ?_⟩
  simp [be64, List.range_succ, Spec.beNat, Nat.toUInt8_eq, UInt8.toNat_ofNat',
    Nat.shiftRight_eq_div_pow]
  omega

/-- info: 'RunThePaper.Artifact.Sha256.be64_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms be64_spec

/-- the padding is the one section 5.1.1 states -/
theorem pad_padded (m : List UInt8) : Spec.Padded m (pad m) :=
  ⟨zeros m.length, be64 (8 * m.length), rfl, by unfold zeros; omega, by unfold zeros; omega,
    (be64_spec _).1, (be64_spec _).2⟩

/-- info: 'RunThePaper.Artifact.Sha256.pad_padded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pad_padded

/-- section 5.1.1 pads a message one way -/
theorem padded_unique {m p : List UInt8} (h : Spec.Padded m p) : p = pad m := by
  obtain ⟨z, l, rfl, hz, hz', hl, hn⟩ := h
  have : z = zeros m.length := by unfold zeros; omega
  have : l = be64 (8 * m.length) :=
    beNat_inj (by rw [hl, (be64_spec _).1]) (by rw [hn, (be64_spec _).2])
  subst_vars
  rfl

/-- info: 'RunThePaper.Artifact.Sha256.padded_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms padded_unique

/-- the padded message is whole blocks -/
theorem pad_length (m : List UInt8) : (pad m).length % 64 = 0 := by
  simp [pad, be64, zeros]
  omega

/-- info: 'RunThePaper.Artifact.Sha256.pad_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pad_length

/-- an or of bits above `2 ^ n` and bits below it is their sum -/
theorem or_mul (a b n : Nat) (h : b < 2 ^ n) : a * 2 ^ n ||| b = a * 2 ^ n + b := by
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt h]

/-- info: 'RunThePaper.Artifact.Sha256.or_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms or_mul

/-- four bytes joined into a word are their big-endian number -/
theorem join_eq (x0 x1 x2 x3 : UInt8) :
    (x0.toUInt32 <<< 24 ||| x1.toUInt32 <<< 16 ||| x2.toUInt32 <<< 8 ||| x3.toUInt32).toBitVec =
      BitVec.ofNat 32 (Spec.beNat [x0, x1, x2, x3]) := by
  have := x0.toNat_lt; have := x1.toNat_lt; have := x2.toNat_lt; have := x3.toNat_lt
  apply BitVec.eq_of_toNat_eq
  rw [UInt32.toNat_toBitVec, BitVec.toNat_ofNat]
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.shiftLeft_eq,
    Spec.beNat, List.length_cons, List.length_nil]
  simp only [show (24 : UInt32).toNat % 32 = 24 from rfl, show (16 : UInt32).toNat % 32 = 16 from rfl,
    show (8 : UInt32).toNat % 32 = 8 from rfl]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.or_assoc, Nat.or_assoc, or_mul _ _ 8 (by omega), or_mul _ _ 16 (by omega),
    or_mul _ _ 24 (by omega)]
  omega

/-- info: 'RunThePaper.Artifact.Sha256.join_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms join_eq

/-- the word at `4 t` is the standard's word `t` -/
theorem word_eq (b : List UInt8) (t : Nat) (h : 4 * t + 4 ≤ b.length) :
    (word b (4 * t)).toBitVec = Spec.word b t := by
  have e : (b.drop (4 * t)).take 4 =
      [b.getD (4 * t) 0, b.getD (4 * t + 1) 0, b.getD (4 * t + 2) 0, b.getD (4 * t + 3) 0] := by
    apply List.ext_getElem?
    intro j
    have h0 : 4 * t < b.length := by omega
    have h1 : 4 * t + 1 < b.length := by omega
    have h2 : 4 * t + 2 < b.length := by omega
    have h3 : 4 * t + 3 < b.length := by omega
    rcases j with _ | _ | _ | _ | j <;>
      simp [List.getD_eq_getElem?_getD, h0, h1, h2, h3] <;> omega
  rw [word, join_eq, Spec.word, e]

/-- info: 'RunThePaper.Artifact.Sha256.word_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms word_eq

/-- a word of a list of the schedule's words, below its length -/
theorem getD_w (b : List UInt8) {i m : Nat} (h : i < m) :
    ((List.range m).map (Spec.w b)).getD i 0#32 = Spec.w b i := by
  simp [List.getD_eq_getElem?_getD, h]

/-- info: 'RunThePaper.Artifact.Sha256.getD_w' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms getD_w

/-- the message schedule of a block is the recurrence of section 6.2.2, step 1 -/
theorem schedule_eq (b : List UInt8) (hb : b.length = 64) :
    (schedule b).map UInt32.toBitVec = (List.range 64).map (Spec.w b) := by
  unfold schedule
  have step : ∀ n, ((List.range n).foldl (fun w _ => next w)
      ((List.range 16).map fun t => word b (4 * t))).map UInt32.toBitVec =
      (List.range (16 + n)).map (Spec.w b) := by
    intro n
    induction n with
    | zero =>
      rw [List.range_zero, List.foldl_nil, Nat.add_zero, List.map_map]
      refine List.map_congr_left fun t ht => ?_
      have := List.mem_range.mp ht
      rw [Spec.w]
      simp [this, word_eq b t (by omega)]
    | succ n ih =>
      rw [List.range_succ (n := n), List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize List.foldl _ _ _ = w at ih ⊢
      have hl : w.length = 16 + n := by simpa using congrArg List.length ih
      rw [show 16 + (n + 1) = 16 + n + 1 by omega, List.range_succ, List.map_append, next,
        List.map_append, ih]
      simp only [List.map_cons, List.map_nil, hl, UInt32.toBitVec_add, sigma0_eq, sigma1_eq]
      simp only [← getD_map UInt32.toBitVec w, ih, UInt32.toBitVec_zero]
      rw [getD_w b (show 16 + n - 2 < 16 + n by omega), getD_w b (show 16 + n - 7 < 16 + n by omega),
        getD_w b (show 16 + n - 15 < 16 + n by omega), getD_w b (show 16 + n - 16 < 16 + n by omega),
        Spec.w.eq_def b (16 + n)]
      simp [show ¬16 + n < 16 by omega]
  exact step 48

/-- info: 'RunThePaper.Artifact.Sha256.schedule_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms schedule_eq

/-- the rounds over words are the rounds over their bit vectors -/
theorem rounds_eq (ps : List (UInt32 × UInt32)) (v : List UInt32) :
    (ps.foldl (fun v (kt, wt) => round v kt wt) v).map UInt32.toBitVec =
      ((ps.map (Prod.map UInt32.toBitVec UInt32.toBitVec)).foldl
        (fun v (kt, wt) => Spec.round v kt wt) (v.map UInt32.toBitVec)) := by
  induction ps generalizing v with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, ih, round_eq]
    rfl

/-- info: 'RunThePaper.Artifact.Sha256.rounds_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rounds_eq

/-- a fold over the pairs of a list and a list of the same length indexed by `range` -/
theorem foldl_zip_map {α β γ : Type} (f : γ → β → α → γ) (xs : List β) (d : β) (g : Nat → α)
    (c : γ) : (xs.zip ((List.range xs.length).map g)).foldl (fun c (x, y) => f c x y) c =
      (List.range xs.length).foldl (fun c t => f c (xs.getD t d) (g t)) c := by
  induction xs generalizing c g with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.zip_cons_cons, List.foldl_cons,
      List.map_map, ih, List.foldl_cons, List.foldl_map]
    rfl

/-- info: 'RunThePaper.Artifact.Sha256.foldl_zip_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms foldl_zip_map

/-- the sums of two lists of words are the sums of their bit vectors -/
theorem sums_eq (h v : List UInt32) :
    ((h.zip v).map fun (x, y) => x + y).map UInt32.toBitVec =
      ((h.map UInt32.toBitVec).zip (v.map UInt32.toBitVec)).map fun (x, y) => x + y := by
  induction h generalizing v with
  | nil => rfl
  | cons x h ih => cases v <;> simp [ih]

/-- info: 'RunThePaper.Artifact.Sha256.sums_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms sums_eq

/-- a block's compression is the one section 6.2.2 writes -/
theorem block_eq (h : List UInt32) (b : List UInt8) (hb : b.length = 64) :
    (block h b).map UInt32.toBitVec = Spec.compress (h.map UInt32.toBitVec) b := by
  unfold block Spec.compress
  rw [sums_eq, rounds_eq, ← List.zip_map, schedule_eq b hb,
    show (64 : Nat) = (k.map UInt32.toBitVec).length from rfl,
    foldl_zip_map (fun v kt wt => Spec.round v kt wt) _ 0#32]
  simp only [← UInt32.toBitVec_zero, getD_map]

/-- info: 'RunThePaper.Artifact.Sha256.block_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms block_eq

/-- `n` blocks of 64 bytes, joined, are the bytes they are cut from -/
theorem flatten_chunks : ∀ (n : Nat) (p : List UInt8), p.length = 64 * n →
    ((List.range n).map fun i => (p.drop (64 * i)).take 64).flatten = p
  | 0, p, h => by simp_all
  | n + 1, p, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
    have e : ((fun i => (p.drop (64 * i)).take 64) ∘ Nat.succ) =
        fun i => ((p.drop 64).drop (64 * i)).take 64 := by
      funext i
      simp [List.drop_drop, Nat.mul_succ, Nat.add_comm]
    rw [e, flatten_chunks n (p.drop 64) (by simp; omega)]
    simp

/-- info: 'RunThePaper.Artifact.Sha256.flatten_chunks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms flatten_chunks

/-- `blocks` parses whole blocks as section 5.2.1 states -/
theorem blocks_parsed (p : List UInt8) (h : p.length % 64 = 0) : Spec.Parsed p (blocks p) := by
  refine ⟨flatten_chunks _ p (by omega), fun b hb => ?_⟩
  simp only [blocks, List.mem_map, List.mem_range] at hb
  obtain ⟨i, hi, rfl⟩ := hb
  simp
  omega

/-- info: 'RunThePaper.Artifact.Sha256.blocks_parsed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms blocks_parsed

/-- blocks of 64 bytes are the same when their joined bytes are -/
theorem flatten_inj : ∀ {bs cs : List (List UInt8)}, (∀ b ∈ bs, b.length = 64) →
    (∀ c ∈ cs, c.length = 64) → bs.flatten = cs.flatten → bs = cs
  | [], [], _, _, _ => rfl
  | [], c :: _, _, hc, e => by
    have := hc c (by simp)
    simp_all
  | b :: _, [], hb, _, e => by
    have := hb b (by simp)
    simp_all
  | b :: bs, c :: cs, hb, hc, e => by
    simp only [List.flatten_cons] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (by rw [hb b (by simp), hc c (by simp)])
    rw [e1, flatten_inj (fun x hx => hb x (by simp [hx])) (fun x hx => hc x (by simp [hx])) e2]

/-- info: 'RunThePaper.Artifact.Sha256.flatten_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms flatten_inj

/-- section 5.2.1 parses a padded message one way -/
theorem parsed_unique {p : List UInt8} {bs cs : List (List UInt8)} (h : Spec.Parsed p bs)
    (h' : Spec.Parsed p cs) : bs = cs :=
  flatten_inj h.2 h'.2 (h.1.trans h'.1.symm)

/-- info: 'RunThePaper.Artifact.Sha256.parsed_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parsed_unique

/-- the blocks folded over words are the compressions folded over their bit vectors -/
theorem blocks_eq (bs : List (List UInt8)) (hb : ∀ b ∈ bs, b.length = 64) (h : List UInt32) :
    (bs.foldl block h).map UInt32.toBitVec = bs.foldl Spec.compress (h.map UInt32.toBitVec) := by
  induction bs generalizing h with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldl_cons, ih (fun x hx => hb x (by simp [hx])), List.foldl_cons,
      block_eq h b (hb b (by simp))]

/-- info: 'RunThePaper.Artifact.Sha256.blocks_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms blocks_eq

/-- the digest is the hash value of section 6.2.2 over the blocks section 5.2.1 parses from the
message padded as section 5.1.1 states, its eight words in hex -/
theorem digest_eq (s : String) (p : List UInt8) (bs : List (List UInt8))
    (hp : Spec.Padded s.toUTF8.toList p) (hb : Spec.Parsed p bs) :
    digest s = String.join
      ((bs.foldl Spec.compress (init.map UInt32.toBitVec)).map fun x => hex (UInt32.ofBitVec x)) := by
  rw [padded_unique hp] at hb
  obtain rfl := parsed_unique hb (blocks_parsed _ (pad_length _))
  rw [← blocks_eq _ hb.2, List.map_map]
  rfl

/-- info: 'RunThePaper.Artifact.Sha256.digest_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms digest_eq

end RunThePaper.Artifact.Sha256
