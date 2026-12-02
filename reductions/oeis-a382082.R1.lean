import OMAStatements.S_oeis_a382082

/-!
The decimal reversal of an odd-length digit string has the same alternating
digit sum, including when reversing introduces leading zeroes. If the sum
of a Fibonacci number with its reversal is an even-length palindrome, it is
divisible by 11. For an odd-length input this forces the input itself to be
divisible by 11. Its index must then be a multiple of 10.
-/

namespace OMA.R_oeis_a382082_R1

open OMA.S_oeis_a382082

def H1 : Prop :=
  {x : ℕ | (∃ n, x = Nat.fib n) ∧ Even (Nat.digits 10 x).length ∧
    IsPalindrome (x + rev x)}.Finite

def H2 : Prop :=
  {x : ℕ | (∃ n, x = Nat.fib n) ∧ Odd (Nat.digits 10 x).length ∧
    Odd (Nat.digits 10 (x + rev x)).length ∧ IsPalindrome (x + rev x)}.Finite

def H3 : Prop :=
  {x : ℕ | (∃ n, x = Nat.fib (10 * n)) ∧ Odd (Nat.digits 10 x).length ∧
    Even (Nat.digits 10 (x + rev x)).length ∧ IsPalindrome (x + rev x)}.Finite

lemma reverse_mod_eleven (x : ℕ) (ho : Odd (Nat.digits 10 x).length) :
    (rev x : ℤ) ≡ (x : ℤ) [ZMOD 11] := by
  let ds := Nat.digits 10 x
  let zs := ds.map (fun d : ℕ => (d : ℤ))
  have hz : Odd zs.length := by simpa [zs, ds] using ho
  have hs : zs.reverse.alternatingSum = zs.alternatingSum := by
    rw [List.alternatingSum_reverse, pow_succ', hz.neg_one_pow]
    simp
  have hr := Nat.ofDigits_zmodeq' 10 (-1) 11 (by decide) ds.reverse
  have hx := Nat.modEq_eleven_digits_sum x
  rw [Nat.ofDigits_neg_one, List.map_reverse] at hr
  change Nat.ofDigits (10 : ℤ) ds.reverse ≡ zs.reverse.alternatingSum [ZMOD 11] at hr
  rw [hs] at hr
  change ((Nat.ofDigits 10 ds.reverse : ℕ) : ℤ) ≡ (x : ℤ) [ZMOD 11]
  rw [Nat.coe_ofDigits]
  exact hr.trans hx.symm

lemma index_of_eleven_dvd_fib (n : ℕ) (h : 11 ∣ Nat.fib n) : 10 ∣ n := by
  have hg : 11 ∣ Nat.fib (Nat.gcd n 10) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd h (by decide)
  have hpos := Nat.gcd_pos_of_pos_right n (by decide : 0 < 10)
  have hle := Nat.gcd_le_right n (by decide : 0 < 10)
  have hsmall : ∀ i : Fin 11, 0 < i.val → 11 ∣ Nat.fib i.val → i.val = 10 := by decide
  have he : Nat.gcd n 10 = 10 := hsmall ⟨n.gcd 10, by omega⟩ hpos hg
  simpa only [he] using Nat.gcd_dvd_left n 10

lemma index_of_palindrome (n : ℕ) (ho : Odd (Nat.digits 10 (Nat.fib n)).length)
    (hp : IsPalindrome (Nat.fib n + rev (Nat.fib n)))
    (he : Even (Nat.digits 10 (Nat.fib n + rev (Nat.fib n))).length) : 10 ∣ n := by
  have hs := Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq hp) he
  have hr := Int.modEq_iff_dvd.mp (reverse_mod_eleven (Nat.fib n) ho)
  have hsz : (11 : ℤ) ∣ (Nat.fib n : ℤ) + (rev (Nat.fib n) : ℤ) := by exact_mod_cast hs
  apply index_of_eleven_dvd_fib
  have hf : (11 : ℤ) ∣ (Nat.fib n : ℤ) := by omega
  exact_mod_cast hf

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a382082.main := by
  intro h₁ h₂ h₃
  apply Set.Finite.subset ((h₁.union h₂).union h₃)
  rintro x ⟨⟨n, rfl⟩, hp⟩
  rcases Nat.even_or_odd (Nat.digits 10 (Nat.fib n)).length with he | ho
  · exact Or.inl (Or.inl ⟨⟨n, rfl⟩, he, hp⟩)
  rcases Nat.even_or_odd (Nat.digits 10 (Nat.fib n + rev (Nat.fib n))).length with he | hodd
  · obtain ⟨k, hk⟩ := index_of_palindrome n ho hp he
    exact Or.inr ⟨⟨k, congrArg Nat.fib hk⟩, ho, he, hp⟩
  · exact Or.inl (Or.inr ⟨⟨n, rfl⟩, ho, hodd, hp⟩)

end OMA.R_oeis_a382082_R1
