import SK1492ScaleSolo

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


open WindowPrice Erdos366.PacketCosts Finset
open scoped BigOperators
attribute [local instance] Cone.costs
set_option maxHeartbeats 5600000
set_option maxRecDepth 34000
variable {K X : Type} [Field K] [NumberField K] {A : Env X}
  (g : Factor) {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

variable [Finite X] [Nonempty X]

theorem scMux1492 (t : Test K A) (ht : t.Literal) :
    ∃ (D : Type) (_ : Fintype D) (P : Mux K A Unit D 1),
      ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (g : Factor),
      L.testPrice.cost (rescale1492 g t) =
        (P.scale g.val g.val⁻¹ (inv_pos.mpr g.property)).cost L 0 := by
  obtain ⟨D,_,q,W,B,H,hq⟩ := scSolo1492 t ht
  refine ⟨D,inferInstance,Mux.solo q W B H,?_⟩
  intro v κ L g
  rw [ScaledModel.testPrice,Mux.solo_cost,Mux.solo_read]
  simp only [hq,map_sum,Test.read_sum,scWin1492,Test.read_win,Mux.tap_scale,
    Mux.win_scale,Mux.base_scale,Mux.top_scale,Pi.zero_apply,zero_add]
  rfl

theorem scAll1492
    (hs : ∀ {Y D : Type} [Finite Y] [Nonempty Y] {B : Env Y} [Fintype D] (P : Mux K B Unit D 1),
      P.cost (L.scale g.val g.property) 0 =
        g.val⁻¹ * (P.scale g.val g.val⁻¹ (inv_pos.mpr g.property)).cost L 0)
    (t : Test K A) :
    (L.scale g.val g.property).testPrice.cost t =
      g.val⁻¹ * L.testPrice.cost (rescale1492 g t) := by
  induction he : fuel t using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases hl : t.Literal
    · obtain ⟨D,_,P,hP⟩ := scMux1492 t hl
      have ho := hP (L.scale g.val g.property) 1
      simp only [scOne1492,Positive.val_one,inv_one,Mux.solo_scale_one] at ho
      rw [ho,hP,hs]
    unfold Test.Literal at hl
    push Not at hl
    obtain ⟨a, h, hm, hbad⟩ := hl
    obtain ⟨t',ht'⟩ := Multiset.exists_cons_of_mem hm
    rw [← Multiset.singleton_add, add_comm] at ht'
    change Test K A at t'
    change t = t' + Test.tap a h at ht'
    subst t
    by_cases ha : a.m = 0
    · rw [map_add,scTap1492]
      refine tendsto_nhds_unique (tap_limit (L.scale g.val g.property).testPrice_at t' a h ha) ?_
      refine ((tap_limit L.testPrice_at (rescale1492 g t') a (g.val*h) ha).const_mul g.val⁻¹).congr'
        (Eventually.of_forall fun m => ?_)
      have hi : fuel (t' + Test.tap {a with m:=m+1} h) < n := by
        simp [← he,Test.tap,fuel_run,weight,ha]
      have h' := ih _ hi (t' + Test.tap {a with m:=m+1} h) rfl
      rw [map_add,scTap1492] at h'
      exact h'.symm
    have : NeZero a.m := ⟨ha⟩
    obtain ⟨J',T,s,hi,hg⟩ := grow_sector a.cut.le (fun e => hbad ⟨ha,e⟩)
    have hlt : fuel (t'.pull Env.local_fst + Test.tap (grow a s hi) h) < n := by
      simpa [← he,Test.tap,fuel_run,weight,fuel_pull,grow] using hg
    have h' := ih _ hlt (t'.pull Env.local_fst + Test.tap (grow a s hi) h) rfl
    rw [grow_cost a s hi (L.scale g.val g.property).testPrice_at,map_add,scPull1492,
      scTap1492,grow_cost a s hi L.testPrice_at] at h'
    rw [map_add,scTap1492]
    have heq : max (g.val*h) 0 = g.val * max h 0 := by
      rw [mul_max_of_nonneg _ _ g.property.le,mul_zero]
    rw [heq,mul_add] at h'
    have eh : g.val⁻¹ * (T.mass * (g.val * max h 0) * Real.log (Nat.card (ModO K a.m))) =
        T.mass * max h 0 * Real.log (Nat.card (ModO K a.m)) := by
      field_simp [g.property.ne']
    rw [eh] at h'
    exact add_right_cancel h'


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scMux1492
#print axioms Erdos366.Skeleton.Neutral.scAll1492
