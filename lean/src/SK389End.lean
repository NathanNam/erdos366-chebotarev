import SK389Gap
import SK388End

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

theorem tests389 (sys : WindowPrice.System K) (hc : Represents sys (Z.coldLab v₀))
    (hw : sys.W = (realFrame Z v₀).W)
    {r c : ℝ} (hr : 0 < r) (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0))
    (h : ∃ᶠ N : ℕ in atTop, ∀ g : Factor,
      ∑ i, (g * factors388 hr N i).val * gap389 Z v₀ T U V hk (g * factors388 hr N i) ≤
        (∑ i, (g * factors388 hr N i).val) * c + g.val*a N) :
    ∑ v ∈ V, v.place.weight * (sys.C.cost T - (sys.W v κ).cost T) ≤
      sys.C.cost U - sys.C.cost T + c := by
  have hl := remove388 (bdd389 Z v₀ T U V hk) hr a ha h
  rw [price389 Z v₀ T U V hk sys hc hw] at hl
  exact sub_le_iff_le_add'.mp hl

theorem endpoint389 (sys : WindowPrice.System K) (hc : Represents sys (Z.coldLab v₀))
    (hw : sys.W = (realFrame Z v₀).W)
    {r c : ℝ} (hr : 0 < r) (B C : Band) (q t L : ℝ)
    (h : ∃ᶠ N : ℕ in atTop, ∀ g : Factor,
      ∑ i, (g * factors388 hr N i).val * gap389 Z v₀ T U V hk (g * factors388 hr N i) ≤
        (∑ i, (g * factors388 hr N i).val) * c +
          g.val * (L * terminal259 (q*Sensor.ratio B ^ (N+1)) (t*Sensor.ratio C ^ (N+1)))) :
    ∑ v ∈ V, v.place.weight * (sys.C.cost T - (sys.W v κ).cost T) ≤
      sys.C.cost U - sys.C.cost T + c := by
  have hl := mean388 (bdd389 Z v₀ T U V hk) hr B C q t L h
  rw [price389 Z v₀ T U V hk sys hc hw] at hl
  exact sub_le_iff_le_add'.mp hl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tests389
#print axioms Erdos366.Skeleton.Neutral.endpoint389
