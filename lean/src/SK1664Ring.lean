import SK1664Denom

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


open Erdos366.Skeleton.BasisUse
open scoped NumberField BigOperators
omit [IsGalois ℚ E]
variable {p : ℕ} (hp : p.Prime) (r : ℕ)
theorem redInt1664 (x : 𝓞 E) : red1664 hp r (x:E) = modO (p^r) x := by
  have h := eq1664 hp r (int1664 p x) x 1 (by simp)
  simpa only [map_one,one_mul] using h

theorem redZero1664 : red1664 hp r (0:E) = 0 := by
  simpa using redInt1664 hp r (0 : 𝓞 E)

theorem redOne1664 : red1664 hp r (1:E) = 1 := by
  simpa using redInt1664 hp r (1 : 𝓞 E)

theorem redAdd1664 {a b : E} (ha : a ∈ integral1664 E p) (hb : b ∈ integral1664 E p) :
    red1664 hp r (a+b) = red1664 hp r a + red1664 hp r b := by
  obtain ⟨x,c,hx,hc⟩ := fraction1664 hp r ha
  obtain ⟨y,d,hy,hd⟩ := fraction1664 hp r hb
  have hn : ((x*d+c*y : 𝓞 E) : E) = ((c*d : 𝓞 E) : E) * (a+b) := by
    change (x:E) * (d:E) + (c:E) * (y:E) = (c:E) * (d:E) * (a+b)
    rw [hx,hy]
    ring
  have h := eq1664 hp r ((integral1664 E p).add_mem ha hb) _ _ hn
  simp only [map_mul,map_add] at h
  apply (hc.mul hd).mul_right_inj.mp
  rw [h,← eq1664 hp r ha x c hx,← eq1664 hp r hb y d hy]
  ring

theorem redMul1664 {a b : E} (ha : a ∈ integral1664 E p) (hb : b ∈ integral1664 E p) :
    red1664 hp r (a*b) = red1664 hp r a * red1664 hp r b := by
  obtain ⟨x,c,hx,hc⟩ := fraction1664 hp r ha
  obtain ⟨y,d,hy,hd⟩ := fraction1664 hp r hb
  have hn : ((x*y : 𝓞 E) : E) = ((c*d : 𝓞 E) : E) * (a*b) := by
    change (x:E) * (y:E) = (c:E) * (d:E) * (a*b)
    rw [hx,hy]
    ring
  have h := eq1664 hp r ((integral1664 E p).mul_mem ha hb) _ _ hn
  simp only [map_mul] at h
  apply (hc.mul hd).mul_right_inj.mp
  rw [h,← eq1664 hp r ha x c hx,← eq1664 hp r hb y d hy]
  ring

def ring1664 (K : Type) [Field K] [NumberField K] :
    integral1664 K p →+* ModO K (p^r) where
  toFun x := red1664 hp r x.val
  map_zero' := redZero1664 hp r
  map_one' := redOne1664 hp r
  map_add' x y := redAdd1664 hp r x.property y.property
  map_mul' x y := redMul1664 hp r x.property y.property

theorem redSum1664 {J : Type} (s : Finset J) (a : J → E)
    (ha : ∀ j ∈ s, a j ∈ integral1664 E p) :
    red1664 hp r (∑ j ∈ s, a j) = ∑ j ∈ s, red1664 hp r (a j) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,redZero1664]
  | @insert j t hj ih =>
    have hs : ∀ k ∈ t, a k ∈ integral1664 E p := fun k hk =>
      ha k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hj,Finset.sum_insert hj,
      redAdd1664 hp r (ha j (Finset.mem_insert_self _ _)) ((integral1664 E p).sum_mem hs),ih hs]

theorem redUnit1664 {a : E} (ha : safe p a) (hne : a ≠ 0) (g : Gal(E/ℚ)) :
    IsUnit (red1664 hp r (g a)) := by
  have h (v : PPlace E p) : v.val.abv (g a) = 1 := ha.resolve_left hne v g
  have hy : g a ∈ integral1664 E p := fun v => (h v).le
  have hi : (g a)⁻¹ ∈ integral1664 E p := by
    intro v
    rw [map_inv₀,h v,inv_one]
  refine isUnit_of_dvd_one ⟨red1664 hp r (g a)⁻¹,?_⟩
  rw [← redMul1664 hp r hy hi,mul_inv_cancel₀ (map_ne_zero_iff g g.injective |>.mpr hne),redOne1664]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.redInt1664
#print axioms Erdos366.Skeleton.Neutral.redZero1664
#print axioms Erdos366.Skeleton.Neutral.redOne1664
#print axioms Erdos366.Skeleton.Neutral.redAdd1664
#print axioms Erdos366.Skeleton.Neutral.redMul1664
#print axioms Erdos366.Skeleton.Neutral.ring1664
#print axioms Erdos366.Skeleton.Neutral.redSum1664
#print axioms Erdos366.Skeleton.Neutral.redUnit1664
