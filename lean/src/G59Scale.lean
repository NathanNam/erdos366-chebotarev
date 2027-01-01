import G59Read

namespace Erdos366.ConeBridge
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Gauss
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Empirical
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I K X : Type} [Field K] {v : AbsoluteValue K ℝ} {Z : I → Type} {F : I → Finset Plane}

def scaled (F : I → Finset Plane) (r : ℝ) : I → Finset Plane :=
  fun i => (F i).image (fun x => r • x)

variable {r : ℝ}

def siteEquiv (F : I → Finset Plane) (hr : 0 < r) (i : I) :
    Slots F i ≃ Slots (scaled F r) i :=
  Equiv.ofBijective (fun j => ⟨r • j.val,Finset.mem_image_of_mem _ j.property⟩) (by
    constructor
    · intro a b he
      have h : r • a.val = r • b.val := congrArg Subtype.val he
      apply Subtype.ext
      simpa only [inv_smul_smul₀ hr.ne'] using congrArg (fun z => r⁻¹ • z) h
    intro j
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp j.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩)

def reindex (X : Type) (Z : I → Type) (F : I → Finset Plane) (hr : 0 < r) :
    X × (∀ i, Slots (scaled F r) i → Z i) ≃ X × (∀ i, Slots F i → Z i) where
  toFun x := (x.1,fun i j => x.2 i (siteEquiv F hr i j))
  invFun x := (x.1,fun i j => x.2 i ((siteEquiv F hr i).symm j))
  left_inv x := by simp
  right_inv x := by simp

variable [Fintype I] [∀ i, Fintype (Z i)]

theorem plain_scale (S : (∀ i, Z i) → X → K) (hr : 0 < r)
    (x : X × (∀ i, Slots (scaled F r) i → Z i)) :
    plain (scaled F r) S x = plain F S (reindex X Z F hr x) := by
  unfold plain Body.single
  apply Finset.sum_congr rfl
  intro d _
  have he : x.2 = (fun i _ => d i) ↔ (reindex X Z F hr x).2 = (fun i _ => d i) := by
    constructor
    · exact fun h => funext fun i => funext fun j => congrFun (congrFun h i) (siteEquiv F hr i j)
    intro h
    funext i j
    obtain ⟨k,rfl⟩ := (siteEquiv F hr i).surjective j
    exact congrFun (congrFun h i) k
  by_cases h : x.2 = (fun i _ => d i)
  · simp only [Cone.backs,ite_eq_left h,ite_eq_left (he.mp h)]
    rfl
  simp only [Cone.backs,ite_eq_right h,ite_eq_right (mt he.mpr h),mul_zero]

variable [Fintype X]

theorem raw_price (P : PlanePrice v) (L : Layout Plane X)
    (S : (∀ i, Z i) → X → K) (J : I → Type) [∀ i, Fintype (J i)] (z : ∀ i, J i → Plane) :
    Cone.raw Z J (fromLibrary P) (Cone.finiteCut L) S z =
      P.real (L.prod (Cone.rearLayout Z J z)) (Body.single S (Cone.backs Z J)) := by
  rw [Cone.raw,Cone.finite_price]
  rfl

variable [∀ i, Nonempty (Z i)]

/-- Dilation simply reindexes the rear coordinates. The board for radius r
and the stored tensor at the scaled endpoint sets have the same value. -/
theorem recorded_eq_raw (P : PlanePrice v) (L : Layout Plane X)
    (S : (∀ i, Z i) → X → K) (a : Plane) (hr : 0 < r)
    (hne : ∀ i, (F i).Nonempty) (hh : ∀ i, a ∈ convexHull ℝ (scaled F r i : Set Plane)) :
    Rear.whole P a L (Equiv.refl _) (scaled F r) S =
      Cone.raw Z (Slots F) (fromLibrary P) (Cone.finiteCut L) S (r • points F) := by
  rw [raw_price]
  unfold Rear.whole FlexPrice.real
  rw [erase (F := scaled F r) P L S a (fun i => (hne i).image (fun x => r • x)) hh]
  apply congrArg (WithBot.unbotD 0)
  exact P.val_equiv (reindex X Z F hr)
    (fun _ _ _ h => ⟨h.1,fun i j hj => h.2 i (siteEquiv F hr i j) hj⟩)
    (plain_scale S hr)

end
end Erdos366.ConeBridge
