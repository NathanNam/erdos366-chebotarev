import M68Joint
import BZ77Shares
namespace Erdos366.Fork107
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
open Erdos366.Frob Erdos366.Tile Erdos366.Raise

open Erdos366.First Erdos366.Product Erdos366.Scale
open scoped NumberField


open Erdos366.DriftGate Erdos366.Gate

/-- Child bands for one actual fork, in relative frequencies. -/
def lowerChild (B J C : Sector) (a b : ℝ) : Set ℝ :=
  Icc ((C.lo-J.hi)/(C.lo-B.lo)*a) ((C.hi-J.lo)/(C.hi-B.hi)*b)

def upperChild (B J C : Sector) (a b : ℝ) : Set ℝ :=
  Icc ((J.lo-B.hi)/(C.hi-B.hi)*a) ((J.hi-B.lo)/(C.lo-B.lo)*b)

theorem weight_link {B J C : Sector} (h : Erdos366.Nested.Shares B C J)
    {u v : ℝ} (hp : Shares B C J u v) :
    (u ∈ leftBand B J C ∧ 1/3 ≤ u) ∧ (v ∈ rightBand B J C ∧ 1/3 ≤ v) := by
  obtain ⟨_,_,e,x,hx,z,hz,hy⟩ := hp
  have gap : 0 < z-x := by
    linarith [h.1,h.2.1,J.lt,(Sector.mem_iff.mp hx).2,(Sector.mem_iff.mp hz).1]
  have l : (z-(u*x+v*z))/(z-x) = u := (div_eq_iff gap.ne').mpr (by
    linear_combination -z*e)
  have r : ((u*x+v*z)-x)/(z-x) = v := (div_eq_iff gap.ne').mpr (by
    linear_combination x*e)
  have a := extrema h hx hy hz
  have b := h.2.2 x hx _ hy z hz
  rw [l,r] at a b
  exact ⟨⟨a.1,b.1⟩,⟨a.2,b.2⟩⟩

theorem child_bands {B J C : Sector} (h : Erdos366.Nested.Shares B C J)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IsBand (lowerChild B J C a b) ∧ lowerChild B J C a b ⊆ Iic b ∧
    IsBand (upperChild B J C a b) ∧ upperChild B J C a b ⊆ Iic b := by
  have lo (T : Sector) : T.lo ∈ T := Sector.mem_iff.mpr ⟨le_rfl,T.lt.le⟩
  have hi (T : Sector) : T.hi ∈ T := Sector.mem_iff.mpr ⟨T.lt.le,le_rfl⟩
  have l := h.2.2 _ (lo B) _ (hi J) _ (lo C)
  have r := h.2.2 _ (hi B) _ (lo J) _ (hi C)
  have u : (C.hi-J.lo)/(C.hi-B.hi) ≤ 1 := by
    rw [div_le_iff₀ (by linarith [h.1,h.2.1,J.lt,C.lt] : 0 < C.hi-B.hi)]
    linarith [h.1]
  have w : (J.hi-B.lo)/(C.lo-B.lo) ≤ 1 := by
    rw [div_le_iff₀ (by linarith [h.1,h.2.1,J.lt,B.lt] : 0 < C.lo-B.lo)]
    linarith [h.2.1]
  refine ⟨isBand_Icc (mul_pos (by linarith [l.1]) ha) _,?_,
    isBand_Icc (mul_pos (by linarith [r.2]) ha) _,?_⟩
  · exact fun _ e => e.2.trans (mul_le_of_le_one_left (ha.le.trans hab) u)
  · exact fun _ e => e.2.trans (mul_le_of_le_one_left (ha.le.trans hab) w)

theorem within_top {s : Set ℝ} {b H X : ℝ}
    (hs : IsBand s) (sub : s ⊆ Iic b) (hH : 0 ≤ H) (bound : b*H ≤ X) :
    Admissible s X (rise 0 H s) := by
  refine ⟨hs.window_rise ..,Eventually.of_forall fun _ h => rise_of_notMem _ _ h,
    Eventually.of_forall ?_⟩
  intro x hx
  rw [rise_of_mem _ _ hx,max_eq_right hH]
  exact (mul_le_mul_of_nonneg_right (sub hx) hH).trans bound

theorem step_price {B J C : Sector} (h : Erdos366.Nested.Shares B C J)
    {a b H : ℝ} (ha : 0 < a) (hH : 0 ≤ H) {u v z : ℝ}
    (hp : Shares B C J u v) (hz : z ∈ Icc a b) :
    (u*z ∈ lowerChild B J C a b ∧ H/3 ≤ u*H) ∧
    (v*z ∈ upperChild B J C a b ∧ H/3 ≤ v*H) := by
  obtain ⟨⟨l,hl⟩,⟨r,hr⟩⟩ := weight_link h hp
  have step {t m n : ℝ} (c : t ∈ Icc m n) (h : 1/3 ≤ t) :
      t*z ∈ Icc (m*a) (n*b) ∧ H/3 ≤ t*H :=
    ⟨⟨mul_le_mul c.1 hz.1 ha.le (by linarith),
      mul_le_mul c.2 hz.2 (ha.le.trans hz.1) (by linarith [c.2])⟩,
      by nlinarith [mul_le_mul_of_nonneg_right h hH]⟩
  exact ⟨step l hl,step r hr⟩

/-- A common precision budget at the parent suffices for both child
rectangles. This is the actual product output, including zero child order. -/
theorem one_product (Z : ScaledModel v κ) {E : Type} [Field E] [NumberField E]
    {n L m J : ℕ} {I₁ I₂ : Sector} {C : Cut} {j₁ j₂ : ℕ}
    [IsGalois ℚ E] (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
    (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n)
    (hj : j₁+j₂ ≤ J) (hL : J+n-1 ≤ L) (hm : L < m)
    (h₁ : I₁ ≤ C.I) (h₂ : I₂ ≤ C.I) (h : Erdos366.Nested.Shares I₁ I₂ C.J)
    {a b H : ℝ} (ha : 0 < a) (hab : a ≤ b) (hH : 0 ≤ H)
    (bound : b*H ≤ top v.resPrime n L m)
    (Ω : World Z.series) (x y : Ω.Val (fun _ => ModO E (p^L)))
    (hx : Ω.Has (arithmetic Z I₁ ι σ 0 j₁ L m (rise 0 H (lowerChild I₁ C.J I₂ a b))) x)
    (hy : Ω.Has (arithmetic Z I₂ ι σ 0 j₂ L m (rise 0 H (upperChild I₁ C.J I₂ a b))) y) :
    Output Z ι σ 0 C (j₁+j₂) L m (rise 0 (H/3) (Icc a b)) Ω (x*y) := by
  obtain ⟨s,sl,t,tl⟩ := child_bands h ha hab
  have w := isBand_Icc ha b
  have hb : Icc a b ⊆ Iic b := fun _ hz => hz.2
  have q := within_top w hb (by positivity : 0 ≤ H/3)
    (show b*(H/3) ≤ top v.resPrime n L m from
      (mul_le_mul_of_nonneg_left (by linarith : H/3 ≤ H) (ha.le.trans hab)).trans bound)
  have all := (theorem_6_8.{0,0} Z).rectangles (j₁ := j₁) (j₂ := j₂)
    ι σ 0 H H (H/3) hκ hJ hn hj hL hm h₁ h₂
    (Or.inl ⟨h.1,h.2.1⟩) s t w
  simp only [sub_zero] at all
  refine all (within_top s sl hH bound) (within_top t tl hH bound) q ?_ Ω x y hx hy
  intro u v uv z hz
  have e := step_price h ha hH uv hz
  exact ⟨fun _ => e.1,fun _ => e.2⟩

end
end Erdos366.Fork107
#check Erdos366.Fork107.lowerChild
#print axioms Erdos366.Fork107.lowerChild
#check Erdos366.Fork107.upperChild
#print axioms Erdos366.Fork107.upperChild
#check Erdos366.Fork107.weight_link
#print axioms Erdos366.Fork107.weight_link
#check Erdos366.Fork107.child_bands
#print axioms Erdos366.Fork107.child_bands
#check Erdos366.Fork107.within_top
#print axioms Erdos366.Fork107.within_top
#check Erdos366.Fork107.step_price
#print axioms Erdos366.Fork107.step_price
#check Erdos366.Fork107.one_product
#print axioms Erdos366.Fork107.one_product
