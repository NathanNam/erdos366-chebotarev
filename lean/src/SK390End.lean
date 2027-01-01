import SK390Bound
import SK389End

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

theorem common390 (sys : WindowPrice.System K) (hc : Represents sys (Z.coldLab v₀))
    (hwarm : sys.W = (realFrame Z v₀).W) (B : Band)
    {w v y : ℝ} (hw : 0 < w) (hv : 0 < v) (hy : 0 < y) (L : ℝ)
    (h : ∃ᶠ N : ℕ in atTop, ∀ (g : Factor) (α ε : ℝ), 0 < ε →
      ∑ i, (g * factors388 (Sensor.ratio_pos B) N i).val *
          gap389 Z v₀ T U V hk (g * factors388 (Sensor.ratio_pos B) N i) ≤
        g.val * L * chain390 w v (Sensor.ratio B) y α (N+1) + ε) :
    ∑ a ∈ V, a.place.weight * (sys.C.cost T - (sys.W a κ).cost T) ≤
      sys.C.cost U - sys.C.cost T + L * goal390 w v (Sensor.ratio B) y := by
  refine endpoint389 Z v₀ T U V hk sys hc hwarm (Sensor.ratio_pos B) B B w v L ?_
  exact h.mono fun N hN g =>
    bound390 hw hv (Sensor.ratio_pos B) (Sensor.ratio_lt B) hy L N g _ (hN g)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.common390
