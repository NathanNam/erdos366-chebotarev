import R59Realize
import T5Hull

namespace Erdos366.ConeBridge
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Cone
open Erdos366.Prices
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {K I X : Type} [Field K] {v : AbsoluteValue K ℝ} {Z : I → Type}

/-- Keep the same space at every stage, imposing just the selected equalities. -/
def mask (f : X → ∀ i, Z i) (T : X → K) (s : Finset I) (y : (∀ i, Z i) × X) : K :=
  if ∀ i ∈ s, y.1 i = f y.2 i then T y.2 else 0

theorem mask_readable (L : Layout Plane X) (T : X → K) (f : X → ∀ i, Z i)
    (a : Plane) (s : Finset I) (i : I) (A : Finset Plane)
    (hr : Tap.Readable L T (fun x => f x i) A) :
    Tap.Readable ((Layout.atom a (∀ i, Z i)).prod L) (mask f T s)
      (fun y => f y.2 i) A := by
  intro b hb
  obtain ⟨g,hg,he⟩ := hr b hb
  refine ⟨fun y => g y.2,fun x y h => hg _ _ h.2,?_⟩
  intro y hy
  exact he _ (fun hn => hy (by simp [mask,hn]))

theorem mask_insert (f : X → ∀ i, Z i) (T : X → K) (s : Finset I)
    (i : I) (a : Plane) (y : (∀ i, Z i) × X) :
    mask f T (insert i s) y = Tap.copies (mask f T s) (fun x => f x.2 i) {a}
      (y, fun _ => y.1 i) := by
  have ha : Nonempty (↥({a} : Finset Plane)) := ⟨⟨a,Finset.mem_singleton_self a⟩⟩
  by_cases h : y.1 i = f y.2 i <;> simp [mask,Tap.copies,h]

/-- All components whose respective readable sets enclose a single site
can be recorded jointly at that site, with unchanged price even at zero. -/
theorem free_record [Fintype I] [Fintype X] [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]
    (P : PlanePrice v) (L : Layout Plane X) (T : X → K) (f : X → ∀ i, Z i)
    (a : Plane) (F : I → Finset Plane) (hne : ∀ i, (F i).Nonempty)
    (hh : ∀ i, a ∈ convexHull ℝ (F i : Set Plane))
    (hr : ∀ i, Tap.Readable L T (fun x => f x i) (F i)) :
    P.val ((Layout.atom a (∀ i, Z i)).prod L)
      (fun y => if y.1 = f y.2 then T y.2 else 0) = P.val L T := by
  let W := (Layout.atom a (∀ i, Z i)).prod L
  apply le_antisymm
  · have bound (s : Finset I) : P.val W (mask f T s) ≤ P.val L T := by
      induction s using Finset.induction_on with
      | empty =>
        exact P.val_le_of_pull ((Layout.atom a (∀ i, Z i)).local_snd L)
          (by intro y; simp [mask])
      | @insert i s _ ih =>
        have hx := Tap.many_le P.ultra (fromLibrary P) W (mask f T s) (fun y => f y.2 i)
          (hne i) (mask_readable L T f a s i _ (hr i)) {a}
        have hs : (({a} : Finset Plane) : Set Plane) ⊆ convexHull ℝ (F i : Set Plane) := by
          simpa using hh i
        rw [Tap.width_union_hull (hne i) hs,sub_self,zero_mul,WithBot.coe_zero,add_zero] at hx
        have hd : W.Local (W.prod (Tap.sites {a} (Z i))) (fun y => (y,fun _ => y.1 i)) := by
          intro b x y h
          exact ⟨h,fun j hj => congrFun (h.1 (hj.trans (Finset.mem_singleton.mp j.property))) i⟩
        exact (P.val_le_of_pull hd (mask_insert f T s i a)).trans (hx.trans ih)
    have hm : mask f T Finset.univ = (fun y => if y.1 = f y.2 then T y.2 else 0) := by
      funext y
      simp [mask,funext_iff]
    rw [← hm]
    exact bound Finset.univ
  · refine P.val_le_of_push ((Layout.atom a (∀ i, Z i)).local_snd L) (fun x => ?_)
    rw [Fintype.sum_prod_type]
    simp

end
end Erdos366.ConeBridge
