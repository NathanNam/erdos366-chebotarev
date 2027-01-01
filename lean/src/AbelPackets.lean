import AbelEnd

namespace Global366.SlotEnergy.Component
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Splice.Cross.Tail Splice.Cross.Tail.Sink Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open Splice.Cross.Tail.Reflection.Progression
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem estimates_all (A : ℤ) : Estimates A :=
  estimates_of_inputs (inputs_of_cutoffs (cutoff_of_carries
    (Sink.assemble (side_all A) (geometry_at A)) ((side_iff A).mp (side_all A))))

theorem per_mark_all (A : ℤ) : PerMark A :=
  select_scales (estimates_all A)

theorem assembly_all (A : ℤ) : Assembly A :=
  Global366.SlotEnergy.Component.assemble (per_mark_all A)

theorem packet_cover_all (A : ℤ) : DegreeCover A 0.0514157 :=
  cover (assembly_all A)

theorem scale_cut {η : ℝ} (he : 0 < η) (c : ℝ) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ m : ℕ, b ≤ m → c/(m:ℝ) ≤ η := by
  obtain ⟨b,h⟩ := exists_nat_gt (c/η)
  refine ⟨b+1,by omega,fun m hm => ?_⟩
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hbm : (b:ℝ) ≤ m := by exact_mod_cast (show b ≤ m by omega)
  rw [div_le_iff₀ mp,mul_comm]
  exact (div_le_iff₀ he).mp (h.le.trans hbm)

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
def AtCost (x y : E) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ (P S L : Type) (_ : Fintype P) (_ : Fintype S) (_ : Fintype L)
    (d : Presentation x y P S L n), d.Regular ∧
    errors d.data x y n ≤ ε * (Module.finrank ℚ E * Orders.J n)

theorem cost_of_rows {x y : E} {C B T : ℝ} {j M k n : ℕ} {η ε : ℝ}
    (h : RowBounds x y C B T j M k n η)
    (hp : 0 ≤ ε) (hb : stage C B T j M k n η ≤ ε/6) : AtCost x y n ε := by
  obtain ⟨P,S,L,p,s,l,d,hr,h1,h2,h3⟩ := h
  refine ⟨P,S,L,p,s,l,d,hr,?_⟩
  have hc : 0 ≤ cubic E n := by unfold cubic; positivity
  have hJ : (ε/6)*cubic E n ≤ ε*(Module.finrank ℚ E*Orders.J n) := by
    unfold cubic Orders.J
    rw [← sub_nonneg]
    ring_nf
    positivity
  have ha := (mul_le_mul_of_nonneg_right hb hc).trans hJ
  unfold stage at ha
  unfold errors
  linarith only [ha,h1,h2,h3]

end
end Global366.SlotEnergy.Component
open Global366.SlotEnergy.Component
#print axioms estimates_all
#print axioms per_mark_all
#print axioms assembly_all
#print axioms packet_cover_all
#print axioms scale_cut
#print axioms AtCost
#print axioms cost_of_rows
