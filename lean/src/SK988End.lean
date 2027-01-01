import SK986End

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {ι U : Type} {u : Ultrafilter ι} (C : Series u) [Fintype U]
    (I : Sector) (Y : ι → Type) [∀ j, Finite (Y j)] [∀ j, Nonempty (Y j)]
    (h : U → ℝ)
set_option maxHeartbeats 6700000
set_option maxRecDepth 35000

variable {X : ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)}

theorem subtract988 (hh : ∀ k, 0 ≤ h k)
    (bare windows : Read C A) (hb : bare ≤ windows)
    (Q : Read C (fun j => (A j).prod (Env.pi (fun _ : U => Env.atom I (Y j)))))
    (integral fee : Asymptotic u)
    (hu : (windows.prod (noise986 C I Y h) ⊔ Q).UB (windows.prod (noise986 C I Y h))
      (fee + integral)) :
    ((bare.prod (noise986 C I Y h) ⊔ Q).cost - bare.cost) -
      (tapBill986 u I Y h + integral) - (windows.cost - bare.cost) ≤ fee := by
  have hm : bare.prod (noise986 C I Y h) ≤ windows.prod (noise986 C I Y h) := by
    apply Read.le_iff.mpr
    intro W z hz
    obtain ⟨h₁,h₂⟩ := sees_prod.mp hz
    exact sees_prod.mpr ⟨h₁.mono hb,h₂⟩
  have hc := (hu.mono (sup_le_sup hm le_rfl) le_rfl).cost
  rw [Read.prod_cost,noiseCost986 C I Y h hh] at hc
  rw [sub_le_iff_le_add,sub_le_iff_le_add,sub_le_iff_le_add]
  exact hc.trans_eq (by abel)

omit [∀ j, Finite (Y j)] [∀ j, Nonempty (Y j)] in
theorem shiftBill988 (g : ℝ) :
    tapBill986 u I Y (fun k => h k+g) =
      tapBill986 u I Y h + tapBill986 u I Y (fun _ : U => g) := by
  unfold tapBill986
  rw [← Asymptotic.mk_add]
  refine congrArg _ (funext fun j => ?_)
  simp only [mul_add,add_mul,Finset.sum_add_distrib]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.subtract988
#print axioms Erdos366.Skeleton.Neutral.shiftBill988
