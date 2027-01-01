import SK228Taps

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


open WindowPrice
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

omit [IsGalois ℚ E] in
/-- Pass a bound on the difference of two readings to the cold price.
Only the final test incurs a product formula error. The initial test
uses domination, and all data are fixed as the temperature goes to zero. -/
theorem coldDiff229 (sys : WindowPrice.System E) (v : FinPlace E)
    (P Q : Test E A) (hp : P.Pure) (hq : Q.Pure) (b : ℝ)
    (h : ∀ κ : ℝ, 0 < κ → ∀ Z : ScaledModel v κ,
      (Q.read Z).cost - (P.read Z).cost ≤ Asymptotic.const Z.U b) :
    sys.C.cost Q - sys.C.cost P ≤ b := by
  apply sub_nonpos.mp
  have hlim : Tendsto (fun κ : ℝ => κ * (Q.fee / v.place.weight))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      (a := 0) (s := Set.Ioi (0 : ℝ))
      ((tendsto_id (α := ℝ)).mul_const (Q.fee / v.place.weight))
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with κ hk
  have hw : (sys.W v κ).cost Q - (sys.W v κ).cost P ≤ b := by
    transfer_price sys.W_transfer v hk
    intro Z
    rw [← Asymptotic.const_le (u := Z.U), map_sub, Z.const_testPrice, Z.const_testPrice]
    exact h κ hk Z
  exact le_trans (by linarith only [hw, sys.dom v hk hp]) (sys.pf_single v hk hq)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.coldDiff229
