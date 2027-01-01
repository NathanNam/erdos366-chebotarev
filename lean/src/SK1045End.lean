import SK1044End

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


open Finset Real Sensor Profile Asymptotic ScaledModel
attribute [local instance] Cone.costs
variable {U X Y : Type} [Fintype U] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {C : PriceModel} (I : Sector) (h : U → ℝ)
set_option maxHeartbeats 800000
set_option maxRecDepth 35000

theorem floor1045 (A : Env X) {b : Body C X} (hb : b.Sep) (q : Body C (X × (U → Y))) :
    I.mass * log (Nat.card Y) * (∑ k, h k) ≤
      (joined1008 h b q).cost (A.prod (Env.pi (fun _ : U => Env.atom I Y))) - b.cost A := by
  let c := fun k => Body.tap C (up (h k)) (id : Y → Y)
  let B := fun _ : U => Env.atom I Y
  let a := ∑ k, (c k).comap (fun x : U → Y => x k)
  have hc : ∀ k, (c k).Sep := fun _ => Body.sep_tap _
  have ha : a.Sep := Body.sep_pi (Y:=fun _ : U => Y) hc
  have ha' : a.cost (.pi B) = I.mass * log (Nat.card Y) * (∑ k, h k) := by
    unfold a
    rw [Costs.cost_pi B hc,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold c B
    rw [← Body.taps_singleton, Costs.cost_atom _ _ _ (Finset.singleton_nonempty _),
      Sector.w_singleton,Sector.dot_up]
    ring
  have he : joined1008 h b q = b.comap Prod.fst + a.comap Prod.snd + q := by
    simp only [joined1008,a,c,Body.comap_sum,Body.comap_tap,Function.comp_def,id_eq]
  apply le_sub_iff_add_le.mpr
  rw [add_comm,← ha',← Costs.cost_prod A (.pi B) hb ha]
  apply Costs.cost_mono _ (hb.prod ha) (sep1008 h hb q)
  rw [he]
  exact Body.le_add _ _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.floor1045
