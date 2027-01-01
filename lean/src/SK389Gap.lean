import SK181AuxPaired
import SK260Hom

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


open Erdos366.PacketCosts OAI.NumberTheory.Beal.WindowPrice Finset
open OAI.NumberTheory.Beal.WindowPrice.Pool
open OAI.NumberTheory.Beal.Mean
variable {K : Type} [Field K] [NumberField K]
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {e : K →+* F} {S₀ : Gauss.System e} (Z : Gauss.Zoom S₀) (v₀ : FinPlace K)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} (T U : Test K A)
    (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ)

def gap389 (g : Factor) : ℝ :=
  ∑ v ∈ V, v.place.weight * ((frozen Z v₀ g).testPrice.cost T - (thermal Z v hk g).cost T)
    - ((frozen Z v₀ g).testPrice.cost U - (frozen Z v₀ g).testPrice.cost T)

theorem bdd389 : Mean.Bdd (gap389 Z v₀ T U V hk) :=
  (Bdd.sum V _ (fun v _ =>
    ((TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) T).sub
      (TestPrice.cost_bdd (thermal_at Z v hk) T)).smul v.place.weight)).sub
    ((TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) U).sub
      (TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) T))

theorem price389 (sys : WindowPrice.System K) (hc : Represents sys (Z.coldLab v₀))
    (hw : sys.W = (realFrame Z v₀).W) :
    dilation (gap389 Z v₀ T U V hk) =
      ∑ v ∈ V, v.place.weight * (sys.C.cost T - (sys.W v κ).cost T) -
        (sys.C.cost U - sys.C.cost T) := by
  have he : sys.C = (realFrame Z v₀).C := TestPrice.ext fun t => hc t
  rw [he,hw]
  unfold gap389
  simp only [C_cost,W_cost _ _ _ _ hk,Mean.sub,Mean.sum,Mean.mul]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.gap389
#print axioms Erdos366.Skeleton.Neutral.bdd389
#print axioms Erdos366.Skeleton.Neutral.price389
