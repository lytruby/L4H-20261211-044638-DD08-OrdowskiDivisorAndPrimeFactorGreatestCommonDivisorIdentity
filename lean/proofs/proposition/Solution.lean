import Target

/-!
Ordowski's identity. Let `g` be the gcd of `p - 1` over the prime factors `p` of `n`.
Every prime factor is a divisor, so the gcd over divisors divides `g`.
Conversely each prime factor satisfies `p ≡ 1 [MOD g]`; a divisor of `n` is a product
of prime factors of `n`, hence `d ≡ 1 [MOD g]`, so `g` divides every `d - 1`.
-/

theorem ordowski_modEq (n g : ℕ) (hn : n ≠ 0)
    (hp : ∀ p ∈ n.primeFactors, g ∣ p - 1) :
    ∀ d : ℕ, d ∣ n → 1 ≡ d [MOD g] := by
  intro d
  induction d using Nat.recOnMul with
  | zero =>
    intro h
    exact absurd (Nat.eq_zero_of_zero_dvd h) hn
  | one => intro _; exact Nat.ModEq.refl 1
  | prime p hpp =>
    intro h
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, h, hn⟩
    exact (Nat.modEq_iff_dvd' hpp.one_lt.le).mpr (hp p hmem)
  | mul a b ha hb =>
    intro h
    have h1 : 1 ≡ a * b [MOD g] := by
      simpa using (ha (dvd_trans (dvd_mul_right a b) h)).mul
        (hb (dvd_trans (dvd_mul_left b a) h))
    exact h1

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  apply Nat.dvd_antisymm
  · apply Finset.gcd_mono
    intro p hp
    have h := Nat.mem_primeFactors.mp hp
    exact Nat.mem_divisors.mpr ⟨h.2.1, hn0⟩
  · apply Finset.dvd_gcd
    intro d hd
    have hd' := Nat.mem_divisors.mp hd
    have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd'.1 (by omega)
    have key := ordowski_modEq n (n.primeFactors.gcd (fun p => p - 1)) hn0
      (fun p hp => Finset.gcd_dvd hp) d hd'.1
    exact (Nat.modEq_iff_dvd' hdpos).mp key
