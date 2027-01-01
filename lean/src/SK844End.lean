import SK843End
import SK842End
import SK840End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Finset Erdos366.Register
set_option maxHeartbeats 4100000
set_option maxRecDepth 26000
variable {I J C : Type} [Fintype I] [Fintype J]
    (B : I → Band) (u : I → C) (D : J → Band) (v : J → C) {κ : ℝ} (hk : 0 < κ)

include hk in
theorem realize844
    (he : ∀ F, tally817 univ u (fun i => endpoints837 κ (B i)) F =
      tally817 univ v (fun j => endpoints837 κ (D j)) F)
    (N : C → Prop)
    (hd : ∀ i j, i ≠ j → (N (u i) ↔ N (u j)) → (B i).hi ≤ (B j).lo ∨ (B j).hi ≤ (B i).lo)
    {l : ℕ} (hc : Fintype.card J = l) :
    ∃ (t : Spacing.Data l) (τ : J ≃ Fin l),
      (∀ j, t.p (τ j) = κ / (D j).lo) ∧
      (∀ j, t.q (τ j) = κ / (D j).hi) ∧
      (∀ j z, t.x z (τ j) = if N (v j) then star z else z) ∧
      t.r = mass843 B κ ∧ interaction802 t = fee843 B (N ∘ u) κ := by
  obtain ⟨s,σ,hp,hq,hn⟩ := lists843 B (N ∘ u) κ hk rfl hd
  obtain ⟨t,τ,hp',hq',hn'⟩ := lists843 D (N ∘ v) κ hk hc
    (disjoint842 B u D v hk he N hd)
  obtain ⟨hm,hf⟩ := both840 N B u D v he s σ hp hq hn t τ hp' hq' hn'
  obtain ⟨hm',hf'⟩ := exact843 B (N ∘ u) κ s σ hp hq hn
  refine ⟨t,τ,hp',hq',?_,hm.symm.trans hm',hf.symm.trans hf'⟩
  intro j z
  simp only [Spacing.Data.x,hn' j,Function.comp_apply]

include hk in
theorem positive844 : 0 ≤ mass843 B κ := by
  exact sum_nonneg fun i _ => sub_nonneg.mpr (div_lt_div_of_pos_left hk (B i).pos (B i).lt).le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.realize844
#print axioms Erdos366.Skeleton.Neutral.positive844
