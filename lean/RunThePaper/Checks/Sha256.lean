import RunThePaper.Artifact.Sha256

/-!
# Checks of SHA-256

The digests of FIPS 180-4's examples (the empty string, `abc`, the 448-bit message), of messages
at the padding boundaries (55, 56 and 64 bytes) and of a string with multibyte characters, each
pinned to the digest Python's `hashlib.sha256` gives for the same UTF-8 bytes.
-/

open RunThePaper.Artifact

/-- info: "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" -/
#guard_msgs in #eval Sha256.digest ""

/-- info: "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" -/
#guard_msgs in #eval Sha256.digest "abc"

/-- info: "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" -/
#guard_msgs in #eval Sha256.digest "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"

/-- info: "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318" -/
#guard_msgs in #eval Sha256.digest ("".pushn 'a' 55)

/-- info: "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a" -/
#guard_msgs in #eval Sha256.digest ("".pushn 'a' 56)

/-- info: "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb" -/
#guard_msgs in #eval Sha256.digest ("".pushn 'a' 64)

/-- info: "de71fe2a43e09b2e655e9e0c0004552dacf3df2468e82138cbea015433eef3a8" -/
#guard_msgs in #eval Sha256.digest "ℚ ∈ group mean"
