import SK201Clear
import SK1555Inverse
import SK140Units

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
variable {p : ℕ}

def integral1664 (K : Type) [Field K] [NumberField K] (p : ℕ) : Subring K where
  carrier := {z | ∀ v : PPlace K p, v.val.abv z ≤ 1}
  zero_mem' := fun _ => by simp
  one_mem' := fun _ => by simp
  add_mem' := fun hx hy v => (v.val.isNonarchimedean _ _).trans (max_le (hx v) (hy v))
  mul_mem' := fun {x y} hx hy v => by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (hx v) (v.val.abv.nonneg _)).trans ((one_mul _).le.trans (hy v))
  neg_mem' := fun {x} hx v => by rw [v.val.abv.map_neg]; exact hx v

theorem int1664 (p : ℕ) (x : 𝓞 E) : (x:E) ∈ integral1664 E p :=
  fun v => v.val.abv_le_one x

theorem safe1664 {z : E} (h : safe p z) : z ∈ integral1664 E p := by
  rcases h with h|h
  · exact h.symm ▸ (integral1664 E p).zero_mem
  exact fun v => (h v (AlgEquiv.refl : Gal(E/ℚ))).le

theorem denominator1664 {z : E} (hz : z ∈ integral1664 E p) :
    ∃ a b : 𝓞 E, (a:E) = (b:E) * z ∧ ∀ v : PPlace E p, v.val.abv (b:E) = 1 := by
  let bad := {v : FinPlace E | ¬ v.abv z ≤ 1}
  have hbad : bad.Finite :=
    eventually_cofinite.mp (Place.eventually_iff_fin.mp (Place.eventually_le_one z))
  have hQ := hbad.image (fun v => v.resPrime)
  let Q := hQ.toFinset
  obtain ⟨b,_,hb,a,ha⟩ := clear201 E (fun _ : Unit => z) Q (by
    intro v hv _
    by_contra h
    exact hv (hQ.mem_toFinset.mpr ⟨v,h,rfl⟩))
  refine ⟨a (),b,ha (),fun v => hb v.val ?_⟩
  intro h
  obtain ⟨w,hw,he⟩ := hQ.mem_toFinset.mp h
  exact hw (hz ⟨w,(congrArg Subtype.val he).trans v.property⟩)

theorem fraction1664 (hp : p.Prime) (r : ℕ) {z : E} (hz : z ∈ integral1664 E p) :
    ∃ a b : 𝓞 E, (a:E) = (b:E) * z ∧ IsUnit (modO (p^r) b) := by
  obtain ⟨a,b,he,hb⟩ := denominator1664 hz
  obtain ⟨m,hm⟩ := inverse1555 hp b hb r
  rw [map_mul,mul_comm] at hm
  exact ⟨a,b,he,isUnit_of_dvd_one ⟨_,hm.symm⟩⟩

theorem exists1664 (hp : p.Prime) (r : ℕ) (z : E) :
    ∃ y : ModO E (p^r), z ∈ integral1664 E p →
      ∀ a b : 𝓞 E, (a:E) = (b:E) * z → modO (p^r) b * y = modO (p^r) a := by
  by_cases hz : z ∈ integral1664 E p
  · obtain ⟨a,b,he,hu⟩ := fraction1664 hp r hz
    obtain ⟨u,hm⟩ := hu
    refine ⟨↑(u⁻¹) * modO (p^r) a,?_⟩
    intro _ c d hd
    have eq : d * a = b * c := by
      apply Subtype.ext
      change (d:E) * (a:E) = (b:E) * (c:E)
      rw [he,hd,mul_left_comm]
    have h := congrArg (modO (p^r)) eq
    rw [map_mul,map_mul] at h
    apply (show IsUnit (modO (p^r) b) from ⟨u,hm⟩).mul_right_inj.mp
    rw [mul_left_comm,← mul_assoc (modO (p^r) b),← hm,Units.mul_inv,one_mul,hm]
    exact h
  exact ⟨0,fun h => (hz h).elim⟩

def red1664 (hp : p.Prime) (r : ℕ) (z : E) : ModO E (p^r) :=
  (exists1664 hp r z).choose

theorem eq1664 (hp : p.Prime) (r : ℕ) {z : E} (hz : z ∈ integral1664 E p)
    (a b : 𝓞 E) (he : (a:E) = (b:E) * z) :
    modO (p^r) b * red1664 hp r z = modO (p^r) a :=
  (exists1664 hp r z).choose_spec hz a b he

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.integral1664
#print axioms Erdos366.Skeleton.Neutral.int1664
#print axioms Erdos366.Skeleton.Neutral.safe1664
#print axioms Erdos366.Skeleton.Neutral.denominator1664
#print axioms Erdos366.Skeleton.Neutral.fraction1664
#print axioms Erdos366.Skeleton.Neutral.exists1664
#print axioms Erdos366.Skeleton.Neutral.red1664
#print axioms Erdos366.Skeleton.Neutral.eq1664
