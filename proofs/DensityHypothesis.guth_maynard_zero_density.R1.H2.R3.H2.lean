import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3

open DensityHypothesis

/-- The rectangle-inclusion argument of the parent reduction applies to any set
on which the multiplicities have finite support. -/
private lemma zeroCountOn_le_of_subset {f : ℂ → ℂ} {s t : Set ℂ} (hst : s ⊆ t)
    (ht : (t ∩ Function.support (analyticOrderNatAt f)).Finite) :
    Complex.zeroCountOn f s ≤ Complex.zeroCountOn f t := by
  classical
  have hsub : s ∩ Function.support (analyticOrderNatAt f) ⊆
      t ∩ Function.support (analyticOrderNatAt f) :=
    fun _ hz => ⟨hst hz.1, hz.2⟩
  unfold Complex.zeroCountOn
  rw [finsum_mem_eq_sum _ (ht.subset hsub), finsum_mem_eq_sum _ ht]
  apply Finset.sum_le_sum_of_subset
  intro z hz
  rw [Set.Finite.mem_toFinset] at hz ⊢
  exact hsub hz

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3.H2 := by
  intro σ hσ _
  unfold zetaZeroCount
  apply zeroCountOn_le_of_subset
  · intro z hz
    exact ⟨hσ.trans hz.1, hz.2⟩
  · apply (zetaZeroSet_finite (4 / 5) 2).subset
    intro z hz
    refine ⟨hz.1.1, hz.1.2.1, hz.1.2.2.1, hz.1.2.2.2, ?_⟩
    by_contra hn
    exact hz.2 (Complex.analyticOrderNatAt_eq_zero_of_ne_zero hn)
