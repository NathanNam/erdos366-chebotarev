import TwelveEndpoint
import DegreeMotion

/-! Local peak invariance before choosing a field or a place. The complete
sets of test scores are transported, so no attainment assumption is needed. -/
namespace Global366.SlotEnergy.Component.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 Fontaine93
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

def peakLocal (p : Nat.Primes) (x y : ℂ_[p]) : ℝ :=
  sSup {r | ∃ t : Test p, Fits t x y ∧ net t = r} -
    Profile366.mass * Real.log (max ‖x‖ ‖y‖)

variable {p : Nat.Primes} {Z W u v x y a b : ℂ_[p]}

/-- One direction of test transport, with an ultrametric bound even if no chart exists. -/
def Carries (p : Nat.Primes) (x y a b : ℂ_[p]) : Prop :=
  Motion p x y a b ∧ max ‖a‖ ‖b‖ ≤ max ‖x‖ ‖y‖

theorem Carries.refl (p : Nat.Primes) (x y : ℂ_[p]) : Carries p x y x y :=
  ⟨fun h => ⟨_,_,_,h,rfl,rfl,rfl,id⟩,le_rfl⟩

theorem Carries.trans (h : Carries p x y a b) (g : Carries p a b u v) :
    Carries p x y u v := by
  refine ⟨?_,g.2.trans h.2⟩
  intro f s A hh
  obtain ⟨_,_,_,hB,hb,hg,hd,hD⟩ := h.1 hh
  obtain ⟨_,_,_,hC,hc,hj,hm,hM⟩ := g.1 hB
  exact ⟨_,_,_,hC,hc.trans hb,hj.trans hg,hm.trans hd,hM ∘ hD⟩

theorem Carries.turn (p : Nat.Primes) (x y : ℂ_[p]) : Carries p x y y (-(x+y)) := by
  refine ⟨Motion.turn _ _ _, max_le (le_max_right _ _) ?_⟩
  rw [norm_neg]
  exact IsUltrametricDist.norm_add_le_max _ _

theorem Carries.flip (p : Nat.Primes) (x y : ℂ_[p]) : Carries p x y x (-(x+y)) := by
  refine ⟨Motion.flip _ _ _, max_le (le_max_left _ _) ?_⟩
  rw [norm_neg]
  exact IsUltrametricDist.norm_add_le_max _ _

theorem Carries.scale (x y : ℂ_[p]) (hr : u^3=1) : Carries p x y (u*x) (u*y) := by
  have hu : VExact p.val u 0 := cubeUnit hr (by norm_num)
  refine ⟨Motion.scale _ _ hr, ?_⟩
  rw [norm_mul,norm_mul,hu,neg_zero,Real.rpow_zero,one_mul,one_mul]

theorem Carries.rotate (hz : Z^2+Z+1=0) (u : ℂ_[p]) :
    Carries p (1-u) (Z-Z^2*u) (1-Z*u) (Z-Z^2*(Z*u)) := by
  have hc : Z^3=1 := by linear_combination (Z-1)*hz
  have hr : (Z^2)^3=1 := by rw [← pow_mul,mul_comm 2, pow_mul,hc,one_pow]
  rw [show 1-Z*u=Z^2*(Z-Z^2*u) by linear_combination (Z*u-1)*hc,
      show Z-Z^2*(Z*u)=Z^2*(-((1-u)+(Z-Z^2*u))) by linear_combination (Z-Z^2*u)*hz]
  exact (Carries.turn p _ _).trans (Carries.scale _ _ hr)

theorem Carries.cube (hz : Z^2+Z+1=0) (hv : v^3=u^3) :
    Carries p (1-u) (Z-Z^2*u) (1-v) (Z-Z^2*v) := by
  have hc : Z^3=1 := by linear_combination (Z-1)*hz
  have hf : (v-u)*(v-Z*u)*(v-Z*(Z*u))=0 := by
    linear_combination hv + (-u*v^2+u^2*v)*hz + (u^2*v-u^3)*hc
  rcases mul_eq_zero.mp hf with h|h
  · rcases mul_eq_zero.mp h with g|g
    · rw [sub_eq_zero.mp g]
      exact Carries.refl _ _ _
    · rw [sub_eq_zero.mp g]
      exact Carries.rotate hz u
  · rw [sub_eq_zero.mp h]
    exact (Carries.rotate hz u).trans (Carries.rotate hz (Z*u))

theorem Carries.reflect (hz : Z^2+Z+1=0) (hw : W^2+W+1=0) (u : ℂ_[p]) :
    Carries p (1-u) (Z-Z^2*u) (1-u) (W-W^2*u) := by
  have h : (W-Z)*(W+Z+1)=0 := by linear_combination hw-hz
  rcases mul_eq_zero.mp h with h|h
  · rw [sub_eq_zero.mp h]
    exact Carries.refl _ _ _
  · rw [show W-W^2*u = -((1-u)+(Z-Z^2*u)) by
      linear_combination (1+u)*h - u*hz - u*hw]
    exact Carries.flip _ _ _

theorem Carries.scores (h : Carries p x y a b) :
    {r | ∃ t : Test p, Fits t x y ∧ net t = r} ⊆
    {r | ∃ t : Test p, Fits t a b ∧ net t = r} := by
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨s,hs,he,_⟩ := Motion.test h.1 ht
  exact ⟨s,hs,he⟩

theorem peakLocal_eq (h : Carries p x y a b) (g : Carries p a b x y) :
    peakLocal p x y = peakLocal p a b := by
  unfold peakLocal
  rw [Set.Subset.antisymm h.scores g.scores,le_antisymm g.2 h.2]

theorem peakLocal_motion (hz : Z^2+Z+1=0) (hw : W^2+W+1=0) (hc : u^3=v^3) :
    peakLocal p (1-u) (Z-Z^2*u) = peakLocal p (1-v) (W-W^2*v) :=
  peakLocal_eq ((Carries.cube hz hc.symm).trans (Carries.reflect hz hw v))
    ((Carries.cube hw hc).trans (Carries.reflect hw hz u))

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms peakLocal
#print axioms Carries
#print axioms Carries.refl
#print axioms Carries.trans
#print axioms Carries.turn
#print axioms Carries.flip
#print axioms Carries.scale
#print axioms Carries.rotate
#print axioms Carries.cube
#print axioms Carries.reflect
#print axioms Carries.scores
#print axioms peakLocal_eq
#print axioms peakLocal_motion
