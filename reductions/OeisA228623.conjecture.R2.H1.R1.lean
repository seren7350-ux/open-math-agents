import OMAReductions.R_OeisA228623_conjecture_R2

/-!
The shorter Toeplitz blocks in the prime determinant commute with reversal.
Split their integer kernel into symmetric and skew-symmetric vectors as in
Cantoni and Butler, Linear Algebra and its Applications 13 (1976), 275–288.
Only one row in each reflected pair is needed. The middle row, when it
exists, is needed only for the symmetric system.
-/

namespace OMA.R_OeisA228623_conjecture_R2_H1_R1

private theorem reflected_kernel {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (hA : ∀ i j : Fin m, A i.rev j.rev = A i j)
    {v : Fin m → ℤ} (hv : A.mulVec v = 0) :
    A.mulVec (fun j => v j.rev) = 0 := by
  classical
  funext i
  change (∑ j : Fin m, A i j * v j.rev) = 0
  calc
    _ = ∑ j : Fin m, A i.rev j.rev * v j.rev := by simp only [hA]
    _ = ∑ j : Fin m, A i.rev j * v j :=
      Equiv.sum_comp Fin.revPerm (fun j : Fin m => A i.rev j * v j)
    _ = 0 := congrFun hv i.rev

theorem det_ne_zero_of_half_rows {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (hA : ∀ i j : Fin m, A i.rev j.rev = A i j)
    (hs : ∀ v : Fin m → ℤ, (∀ i, v i.rev = v i) →
      (∀ i : Fin m, i.val ≤ i.rev.val → A.mulVec v i = 0) → v = 0)
    (ha : ∀ v : Fin m → ℤ, (∀ i, v i.rev = -v i) →
      (∀ i : Fin m, i.val < i.rev.val → A.mulVec v i = 0) → v = 0) :
    A.det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v, hne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let w : Fin m → ℤ := fun i => v i.rev
  have hw : A.mulVec w = 0 := reflected_kernel A hA hv
  have hplus : A.mulVec (v + w) = 0 := by rw [Matrix.mulVec_add, hv, hw, add_zero]
  have hminus : A.mulVec (v - w) = 0 := by rw [Matrix.mulVec_sub, hv, hw, sub_self]
  have hs0 := hs (v + w) (fun i => by simp [w, add_comm]) (fun i _ => congrFun hplus i)
  have ha0 := ha (v - w) (fun i => by simp [w]) (fun i _ => congrFun hminus i)
  apply hne
  funext i
  have hp := congrFun hs0 i
  have hm := congrFun ha0 i
  change v i + w i = 0 at hp
  change v i - w i = 0 at hm
  change v i = 0
  omega

theorem reflected_offset {m : ℕ} (n d : ℕ) (i j : Fin m) :
    n + d * i.rev.val - d * j.rev.val = n + d * j.val - d * i.val := by
  have total (k : Fin m) : k.rev.val + k.val = m - 1 := by
    have hk := k.isLt
    change m - (k.val + 1) + k.val = m - 1
    omega
  have hi := congrArg (fun a : ℕ => d * a) (total i)
  have hj := congrArg (fun a : ℕ => d * a) (total j)
  simp only [Nat.mul_add] at hi hj
  omega


/-- Symmetric vectors are determined by their first half, including the middle entry. -/
def H1 : Prop := ∀ n : ℕ, 120 < n → Odd n →
  let d := if n % 3 ≠ 0 ∧ ¬ (2 * n - 3).Prime then 6 else 2
  let m := n / d
  let A := Matrix.of fun i j : Fin m =>
    if (n + d * i.val - d * j.val).Prime ∧ (n + d * j.val - d * i.val).Prime then (1 : ℤ) else 0
  ∀ v : Fin m → ℤ, (∀ i, v i.rev = v i) →
    (∀ i : Fin m, i.val ≤ i.rev.val → A.mulVec v i = 0) → v = 0

/-- Skew-symmetric vectors are determined by their first half, excluding the middle entry. -/
def H2 : Prop := ∀ n : ℕ, 120 < n → Odd n →
  let d := if n % 3 ≠ 0 ∧ ¬ (2 * n - 3).Prime then 6 else 2
  let m := n / d
  let A := Matrix.of fun i j : Fin m =>
    if (n + d * i.val - d * j.val).Prime ∧ (n + d * j.val - d * i.val).Prime then (1 : ℤ) else 0
  ∀ v : Fin m → ℤ, (∀ i, v i.rev = -v i) →
    (∀ i : Fin m, i.val < i.rev.val → A.mulVec v i = 0) → v = 0

theorem main : H1 → H2 → OMA.R_OeisA228623_conjecture_R2.H1 := by
  intro hs ha n hn hodd
  let d := if n % 3 ≠ 0 ∧ ¬ (2 * n - 3).Prime then 6 else 2
  let m := n / d
  let A := Matrix.of fun i j : Fin m =>
    if (n + d * i.val - d * j.val).Prime ∧ (n + d * j.val - d * i.val).Prime then (1 : ℤ) else 0
  change A.det ≠ 0
  apply det_ne_zero_of_half_rows A
  · intro i j
    simp only [A, Matrix.of_apply, reflected_offset, and_comm]
  · exact hs n hn hodd
  · exact ha n hn hodd

end OMA.R_OeisA228623_conjecture_R2_H1_R1
