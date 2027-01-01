import SK388Mean
import SK387Tail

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
variable {r c : ℝ}

theorem mean388 {f : Factor → ℝ} (hf : Mean.Bdd f) (hr : 0 < r)
    (B C : Band) (q t L : ℝ)
    (h : ∃ᶠ N : ℕ in atTop, ∀ g : Factor,
      ∑ i, (g * factors388 hr N i).val * f (g * factors388 hr N i) ≤
        (∑ i, (g * factors388 hr N i).val) * c +
          g.val * (L * terminal259 (q*Sensor.ratio B ^ (N+1)) (t*Sensor.ratio C ^ (N+1)))) :
    dilation f ≤ c := by
  have ht := vanish387 (q:=q) (t:=t) (Sensor.ratio_pos B).le (Sensor.ratio_lt B)
    (Sensor.ratio_pos C).le (Sensor.ratio_lt C)
  refine remove388 hf hr (fun N => L * terminal259 (q*Sensor.ratio B ^ (N+1))
    (t*Sensor.ratio C ^ (N+1))) ?_ h
  simpa only [Function.comp_def,mul_zero] using (ht.comp (tendsto_add_atTop_nat 1)).const_mul L

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mean388
