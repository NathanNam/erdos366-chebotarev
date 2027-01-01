import JetSingle
import OneLayer

/-! Increasing a single order in a product of jet targets adds precisely
one copy of the corresponding residue module. -/
namespace Global366.Jet
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {S ι : Type} [CommRing S]

abbrev Target (x : ι → S) (k : ι → ℕ) := (j : ι) → Trunc (x j) (k j)

def reduceAt (x : ι → S) (k : ι → ℕ) : (ι → S) →ₗ[S] Target x k where
  toFun v j := mk (x j) (k j) (v j)
  map_add' v w := by funext j; exact map_add (mk (x j) (k j)) _ _
  map_smul' c v := by funext j; exact map_smul (mk (x j) (k j)) _ _

theorem reduceAt_apply (x : ι → S) (k : ι → ℕ) (v : ι → S) (j : ι) :
    reduceAt x k v j = mk (x j) (k j) (v j) := rfl

theorem reduce_surj (x : ι → S) (k : ι → ℕ) : Function.Surjective (reduceAt x k) := by
  intro t
  choose v h using fun j => mk_surj (x j) (k j) (t j)
  exact ⟨v,funext h⟩

theorem reduce_zero_iff (x : ι → S) (k : ι → ℕ) (v : ι → S) :
    reduceAt x k v = 0 ↔ ∀ j, (x j) ^ k j ∣ v j := by
  simp only [funext_iff,reduceAt_apply,Pi.zero_apply,mk_zero_iff]

private def cutTo (x : S) (r s : ℕ) (h : s ≤ r) : Trunc x r →ₗ[S] Trunc x s :=
  (Ideal.span ({x^r} : Set S)).liftQ (mk x s) (by
    intro z hz
    exact LinearMap.mem_ker.mpr ((mk_zero_iff _ _ _).mpr
      ((pow_dvd_pow x h).trans (Ideal.mem_span_singleton.mp hz))))

variable [DecidableEq ι]
def bump (k : ι → ℕ) (i j : ι) := k j + if j = i then 1 else 0

def dropAt (x : ι → S) (k : ι → ℕ) (i : ι) : Target x (bump k i) →ₗ[S] Target x k :=
  LinearMap.pi fun j => (cutTo (x j) (bump k i j) (k j) (Nat.le_add_right ..)).comp (LinearMap.proj j)

theorem drop_reduce (x : ι → S) (k : ι → ℕ) (i : ι) (v : ι → S) :
    dropAt x k i (reduceAt x (bump k i) v) = reduceAt x k v := rfl

theorem drop_surj (x : ι → S) (k : ι → ℕ) (i : ι) :
    Function.Surjective (dropAt x k i) := by
  intro t
  obtain ⟨v,rfl⟩ := reduce_surj x k t
  exact ⟨_,drop_reduce x k i v⟩

/-- The component at the increased index with its order written as k i + 1. -/
def focus (x : ι → S) (k : ι → ℕ) (i : ι) :
    Target x (bump k i) →ₗ[S] Trunc (x i) (k i+1) :=
  (cutTo (x i) (bump k i i) (k i+1) (by simp [bump])).comp (LinearMap.proj i)

theorem focus_reduce (x : ι → S) (k : ι → ℕ) (i : ι) (v : ι → S) :
    focus x k i (reduceAt x (bump k i) v) = mk (x i) (k i+1) (v i) := rfl

theorem lower_focus (x : ι → S) (k : ι → ℕ) (i : ι) (t : Target x (bump k i)) :
    lower (x i) (k i) (focus x k i t) = dropAt x k i t i := by
  obtain ⟨v,rfl⟩ := reduce_surj x (bump k i) t
  rw [focus_reduce,lower_mk,drop_reduce,reduceAt_apply]

def focusKer (x : ι → S) (k : ι → ℕ) (i : ι) :
    LinearMap.ker (dropAt x k i) →ₗ[S] LinearMap.ker (lower (x i) (k i)) :=
  ((focus x k i).domRestrict (LinearMap.ker (dropAt x k i))).codRestrict _ (by
    intro t
    change lower (x i) (k i) (focus x k i t.val) = 0
    rw [lower_focus,LinearMap.mem_ker.mp t.property,Pi.zero_apply])

theorem focus_bijective (x : ι → S) (k : ι → ℕ) (i : ι) :
    Function.Bijective (focusKer x k i) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨t,ht⟩ he
    obtain ⟨v,rfl⟩ := reduce_surj x (bump k i) t
    have hz : focus x k i (reduceAt x (bump k i) v) = 0 := congrArg Subtype.val he
    rw [focus_reduce,mk_zero_iff] at hz
    rw [LinearMap.mem_ker,drop_reduce,reduce_zero_iff] at ht
    apply Subtype.ext
    apply (reduce_zero_iff x (bump k i) v).mpr
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [bump,ite_true] using hz
    · simpa only [bump,ite_eq_right hj,Nat.add_zero] using ht j
  · rintro ⟨t,ht⟩
    obtain ⟨a,rfl⟩ := mk_surj (x i) (k i+1) t
    rw [LinearMap.mem_ker,lower_mk,mk_zero_iff] at ht
    let v : ι → S := fun j => if j = i then a else 0
    have hv : reduceAt x (bump k i) v ∈ LinearMap.ker (dropAt x k i) := by
      rw [LinearMap.mem_ker,drop_reduce,reduce_zero_iff]
      intro j
      by_cases hj : j = i
      · subst j
        simpa [v] using ht
      · simp [v,hj]
    refine ⟨⟨_,hv⟩,?_⟩
    apply Subtype.ext
    change focus x k i (reduceAt x (bump k i) v) = mk (x i) (k i+1) a
    rw [focus_reduce,show v i = a by simp [v]]

def atLayer {x : ι → S} (k : ι → ℕ) (i : ι) (hx : IsLeftRegular (x i)) :
    LinearMap.ker (dropAt x k i) ≃ₗ[S] Trunc (x i) 1 :=
  (LinearEquiv.ofBijective _ (focus_bijective x k i)).trans (layer hx (k i))

theorem atLayer_reduce {x : ι → S} (k : ι → ℕ) (i : ι) (hx : IsLeftRegular (x i))
    (v : ι → S) (a : S) (h : reduceAt x (bump k i) v ∈ LinearMap.ker (dropAt x k i))
    (ha : v i = (x i)^k i * a) :
    atLayer k i hx ⟨_,h⟩ = mk (x i) 1 a := by
  have hs : mk (x i) (k i+1) (x i ^ k i * a) ∈ LinearMap.ker (lower (x i) (k i)) := by
    rw [LinearMap.mem_ker,lower_mk,mk_zero_iff]
    exact dvd_mul_right _ _
  have hh : focusKer x k i ⟨_,h⟩ = ⟨_,hs⟩ := by
    apply Subtype.ext
    change focus x k i (reduceAt x (bump k i) v) = mk (x i) (k i+1) (x i ^ k i * a)
    rw [focus_reduce,ha]
  change layer hx (k i) (focusKer x k i ⟨_,h⟩) = _
  rw [hh,layer_mk hx (k i) a hs]

end
end Global366.Jet
#print axioms Global366.Jet.reduceAt_apply
#print axioms Global366.Jet.reduce_surj
#print axioms Global366.Jet.reduce_zero_iff
#print axioms Global366.Jet.drop_reduce
#print axioms Global366.Jet.drop_surj
#print axioms Global366.Jet.focus_reduce
#print axioms Global366.Jet.lower_focus
#print axioms Global366.Jet.focus_bijective
#print axioms Global366.Jet.atLayer
#check Global366.Jet.atLayer_reduce
#print axioms Global366.Jet.atLayer_reduce
