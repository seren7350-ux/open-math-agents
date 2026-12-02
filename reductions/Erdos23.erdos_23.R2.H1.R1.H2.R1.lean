import OMAReductions.R_Erdos23_erdos_23_R2_H1_R1

/-!
For a graph on (5n) vertices with (m) edges, the density normalized by the
square of the order is (2m/(25n²)). The first two goals are the strict density
tails of Balogh, Clemen and Lidický, arXiv:2103.14179, Theorem 2. Their
large-order result applies to these finite statements by the uniform blow-up
argument in Section 2.3. The density using the binomial denominator converges
to the displayed normalization along these blow-ups.

In the remaining band, consider eight independent sets covering each vertex
at least three times. Their degree sums total at least 6m by the handshaking
lemma. One of the eight sets therefore gives the desired cut. The degree
sum also gives a vertex of degree strictly less than 8n/5.
-/

namespace OMA.R_Erdos23_erdos_23_R2_H1_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
    ∀ K : SimpleGraph V, K.CliqueFree 3 →
      400 * K.edgeFinset.card < 1243 * n ^ 2 →
      ∃ S : Finset V,
        (K.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2

def H2 : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
    ∀ K : SimpleGraph V, K.CliqueFree 3 →
      3197 * n ^ 2 < 800 * K.edgeFinset.card →
      ∃ S : Finset V,
        (K.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2

def H3 : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
    ∀ K : SimpleGraph V, K.CliqueFree 3 →
      (∀ L : SimpleGraph V, K ≤ L → L.CliqueFree 3 → L = K) →
      3 * n ^ 2 + 3 ≤ K.edgeFinset.card →
      1243 * n ^ 2 ≤ 400 * K.edgeFinset.card →
      800 * K.edgeFinset.card ≤ 3197 * n ^ 2 →
      (∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, ¬ K.Adj x y) →
        n ^ 2 + ∑ v ∈ S, K.degree v < K.edgeFinset.card) →
      (∃ v : V, 5 * K.degree v < 8 * n) →
      (¬ ∃ C : Fin 8 → Finset V,
        (∀ i, ∀ x ∈ C i, ∀ y ∈ C i, ¬ K.Adj x y) ∧
        ∀ v, 3 ≤ (univ.filter (fun i => v ∈ C i)).card) →
      ∃ S : Finset V,
        (K.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2

lemma cut_of_cover {V : Type} [Fintype V] (K : SimpleGraph V) (n : ℕ)
    (he : K.edgeFinset.card ≤ 4 * n ^ 2 + 3) (C : Fin 8 → Finset V)
    (hind : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, ¬ K.Adj x y)
    (hcover : ∀ v, 3 ≤ (univ.filter (fun i => v ∈ C i)).card) :
    ∃ i, (K.edgeFinset.filter
      (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ C i ↔ y ∈ C i))).card ≤ n ^ 2 := by
  classical
  have hweight : 3 * (∑ v : V, K.degree v) ≤ ∑ i, ∑ v ∈ C i, K.degree v := by
    calc
      3 * (∑ v : V, K.degree v) = ∑ v : V, 3 * K.degree v := by rw [mul_sum]
      _ ≤ ∑ v : V, (univ.filter (fun i => v ∈ C i)).card * K.degree v :=
        sum_le_sum fun v _ => Nat.mul_le_mul_right _ (hcover v)
      _ = ∑ v : V, ∑ i : Fin 8, if v ∈ C i then K.degree v else 0 := by
        apply sum_congr rfl
        intro v _
        rw [← sum_filter, sum_const, smul_eq_mul]
      _ = ∑ i : Fin 8, ∑ v : V, if v ∈ C i then K.degree v else 0 := sum_comm
      _ = ∑ i, ∑ v ∈ C i, K.degree v := by
        apply sum_congr rfl
        intro i _
        rw [← sum_filter]
        simp
  rw [K.sum_degrees_eq_twice_card_edges] at hweight
  by_contra! hbad
  have hbound (i : Fin 8) : (n ^ 2 + 1) + ∑ v ∈ C i, K.degree v ≤ K.edgeFinset.card := by
    have hcut := OMA.R_Erdos23_erdos_23_R2_H1_R1.indep_cut K (C i) (hind i)
    have hi := hbad i
    omega
  have htotal := sum_le_sum (s := (univ : Finset (Fin 8))) (fun i _ => hbound i)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at htotal
  omega

lemma exists_small_degree {V : Type} [Fintype V] (K : SimpleGraph V) (n : ℕ)
    (hcard : Fintype.card V = 5 * n) (he : K.edgeFinset.card < 4 * n ^ 2) :
    ∃ v : V, 5 * K.degree v < 8 * n := by
  classical
  by_contra! hdeg
  have hsum := sum_le_sum (s := (univ : Finset V)) (fun v _ => hdeg v)
  rw [sum_const, card_univ, smul_eq_mul, hcard, ← mul_sum,
    K.sum_degrees_eq_twice_card_edges] at hsum
  nlinarith

theorem main : H1 → H2 → H3 → OMA.R_Erdos23_erdos_23_R2_H1_R1.H2 := by
  intro low high middle n V _ hcard K htri hmax hsize _ hind _
  by_cases hl : 400 * K.edgeFinset.card < 1243 * n ^ 2
  · exact low n V hcard K htri hl
  by_cases hh : 3197 * n ^ 2 < 800 * K.edgeFinset.card
  · exact high n V hcard K htri hh
  have he : K.edgeFinset.card < 4 * n ^ 2 := by omega
  by_cases hc : ∃ C : Fin 8 → Finset V,
      (∀ i, ∀ x ∈ C i, ∀ y ∈ C i, ¬ K.Adj x y) ∧
      ∀ v, 3 ≤ (univ.filter (fun i => v ∈ C i)).card
  · obtain ⟨C, hC, hmult⟩ := hc
    obtain ⟨i, hi⟩ := cut_of_cover K n (by omega) C hC hmult
    exact ⟨C i, hi⟩
  · exact middle n V hcard K htri hmax hsize (by omega) (by omega) hind
      (exists_small_degree K n hcard he) hc

end OMA.R_Erdos23_erdos_23_R2_H1_R1_H2_R1
