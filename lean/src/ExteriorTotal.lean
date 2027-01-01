import ExteriorActive

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open GainLink.Packet GainLink NumberField Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {D : Mesh}
  {l m k cap : ℕ} {X : ℝ}

variable [IsGalois ℚ K] {B : ℝ} {n : ℕ}

def population (A : Station K M) :=
  (univ.filter (fun g : Aut K => cluster A.w A.T.root g)).card

theorem moved (A : Station K M) (φ : K →+* ℂ) (g : Aut K) : partner φ g ≠ g := by
  intro hh
  have hp := partner_root A.T.prime.pos A.T.orderM.pow_eq_one φ g
  rw [hh,←map_inv₀] at hp
  have hn := g.injective hp
  have hz : A.T.root ≠ 0 := A.T.orderM.ne_zero A.T.prime.ne_zero
  have htwo : A.T.root ^ 2 = 1 := by
    rw [pow_two]
    exact (congrArg (· * A.T.root) hn).trans (inv_mul_cancel₀ hz)
  have hd := A.T.orderM.dvd_of_pow_eq_one 2 htwo
  exact (show 2 < M by have := A.T.large; omega).not_ge (Nat.le_of_dvd (by decide) hd)

theorem count_bound (A : Station K M) (h : D.z 0 = 1) (hM : 385 ≤ (M:ℝ)) (hB : 0 ≤ B)
    (a b : ℕ → Prof K) (φ : K →+* ℂ)
    (ht : ∀ g d, Related g d → Tracked M D B n g d a b)
    (he : ∀ t < n, ∀ g, ¬cluster A.w A.T.root g → ∀ u, a t g u ≤ b t g u) :
    (∑ t ∈ range n, (archEmbedding D.N D.z (a t) φ + archEmbedding D.N D.z (b t) φ -
      (archEmbedding D.N D.z (lower (a t) (b t)) φ + archEmbedding D.N D.z (upper (a t) (b t)) φ))) ≤
      (population A : ℝ) * (768 * B / ((M:ℝ)-1)) := by
  simp only [archEmbedding, ite_eq_right (moved A φ _),←sum_add_distrib,←sum_sub_distrib]
  rw [sum_comm]
  unfold population
  rw [←nsmul_eq_mul,←sum_const,sum_filter]
  refine sum_le_sum fun g _ => ?_
  split
  · exact joint_bound h hM hB g (partner φ g) a b (ht g _ (Or.inl rfl))
      (ht g _ (Or.inr ⟨φ,rfl⟩))
  · next hg =>
    have hp := mt (cluster_partner A.T.prime.pos A.w_pow φ g A.T.root).mp hg
    refine sum_nonpos fun t ht' => ?_
    have hx := he t (mem_range.mp ht')
    have hl (d : Aut K) (hd : ¬cluster A.w A.T.root d) :
        gridValues D.z (lower (a t) (b t)) d = gridValues D.z (a t) d ∧
        gridValues D.z (upper (a t) (b t)) d = gridValues D.z (b t) d := by
      constructor <;> funext j <;> simp only [gridValues,lower,upper,
        min_eq_left (hx _ hd _),max_eq_right (hx _ hd _)]
    rw [(hl g hg).1,(hl g hg).2,(hl _ hp).1,(hl _ hp).2,sub_self]

theorem total_bound (A : Station K M) (h : D.z 0 = 1) (hM : 385 ≤ (M:ℝ)) (hB : 0 ≤ B)
    (a b : ℕ → Prof K)
    (ht : ∀ g d, Related g d → Tracked M D B n g d a b)
    (he : ∀ t < n, ∀ g, ¬cluster A.w A.T.root g → ∀ u, a t g u ≤ b t g u) :
    (∑ t ∈ range n, loss D (a t) (b t)) ≤
      (population A : ℝ) * (768 * B / ((M:ℝ)-1)) := by
  have hp : (0:ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  simp only [loss,Mesh.A,archGrid,← add_div,← sub_div,←sum_div,
    ← sum_add_distrib,← sum_sub_distrib]
  have hcard : Fintype.card (K →+* ℂ) = Module.finrank ℚ K := by rw [Embeddings.card]
  rw [sum_comm,div_le_iff₀ hp,mul_comm _ (Module.finrank ℚ K:ℝ),← hcard,
    ←card_univ,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun φ _ => count_bound A h hM hB a b φ ht he

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
#print axioms moved
#print axioms count_bound
#print axioms total_bound
