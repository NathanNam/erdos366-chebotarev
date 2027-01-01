import SK310Linear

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


open Global366.SymStep Global366.GainLink.Packet
open scoped BigOperators
variable (f : S → Profile (Aut E))

variable (n : ℕ)

def marked310 : Marks E (letters310 E S n) (Diagonal.Leaves n) :=
  fun a l g u => a.1 = g ∧ l.val < finalOrders f n g u a.2

def exact310 : Prop :=
  ∀ (a : letters310 E S n) g u, 0 < u → counts (marked310 f n) a g u =
    if a.1 = g then finalOrders f n g u a.2 else 0

omit [IsGalois ℚ E] [Fintype S] in
theorem count310 (hb : ∀ s g u, 0 < u → f s g u ≤ 3*n) :
    exact310 f n := by
  intro a g u hu
  by_cases h : a.1 = g
  · have ht : finalOrders f n g u a.2 ≤ 3*n := by
      cases a.2 with
      | inl i => exact SlotEnergy.orders_bound n i u hu
      | inr s => exact hb s g u hu
    have hm : 3*n ≤ 2^(3*n+1) := (Nat.le_succ _).trans Nat.lt_two_pow_self.le
    simp only [counts,indicator,marked310,h,true_and,ite_true]
    exact Diagonal.marked_count (ht.trans hm)
  · simp [counts,indicator,marked310,h]

omit [IsGalois ℚ E] [Fintype S] in
theorem cells310 (D : Mesh)
    (h : ∀ i, D.Step (fun g u => finalOrders f n g u i))
    (a : letters310 E S n) (l : Diagonal.Leaves n) :
    D.Step (indicator (marked310 f n) a l) := by
  refine ⟨D.positive,D.increasing,?_,?_⟩
  · intro g m hm t ht
    have he : finalOrders f n g t a.2 = finalOrders f n g (D.z m) a.2 :=
      (h a.2).on_cell g m hm t ht
    have heq : marked310 f n a l g t ↔ marked310 f n a l g (D.z m) := by
      unfold marked310
      rw [he]
    unfold indicator
    by_cases ha : marked310 f n a l g t
    · rw [ite_eq_left ha,ite_eq_left (heq.mp ha)]
    · rw [ite_eq_right ha,ite_eq_right (mt heq.mpr ha)]
  · intro g t hp ht
    have he : finalOrders f n g t a.2 = 0 := (h a.2).off_grid g t hp ht
    simp [indicator,marked310,he]

variable (h : exact310 f n) (g : Aut E) (u : ℝ) (hu : 0 < u) (b : ℕ) (hb : 0 < b)

include h hu hb in
omit [IsGalois ℚ E] [Fintype S] in
theorem active310 (a : {j // b ≤ counts (marked310 f n) j g u}) :
    a.val.1 = g := by
  by_contra hn
  have ha := a.2
  rw [h _ _ _ hu,ite_eq_right hn] at ha
  exact hb.not_ge ha

def perm310 (_h : exact310 f n) (_hu : 0 < u) (_hb : 0 < b) :
    {i // b ≤ finalOrders f n g u i} ≃ {j // b ≤ counts (marked310 f n) j g u} where
  toFun i := ⟨(g,i.val), by
    rw [_h _ _ _ _hu,ite_eq_left (show (g,i.val).1 = g from rfl)]
    exact i.2⟩
  invFun a := ⟨a.val.2,by
    have ha := a.2
    rw [_h _ _ _ _hu,ite_eq_left (active310 f n _h g u _hu b _hb a)] at ha
    exact ha⟩
  left_inv _ := rfl
  right_inv a := Subtype.ext (Prod.ext (active310 f n _h g u _hu b _hb a).symm rfl)

variable {c z : E}

def basis310 (h₀ : exact310 f n) (hdet : x*z-y*c = 1)
    (hp : 0 < u) (hk : 0 < b) :
    {B : RowBasis E
      (fun j : {j // b ≤ counts (marked310 f n) j g u} =>
        matrix310 S n x y c z j.val.1 j.val.2)
      (fun i : {i // b ≤ finalOrders f n g u i} => matrix310 S n x y c z g i.val)
        // B.determinant = 1} :=
  Diagonal.unitBasis (perm310 f n g u b h₀ hp hk) (fun _ => rfl)
    ((independent310 (S:=S) (n:=n) hdet g).comp _ Subtype.val_injective)

def system310 (h₀ : exact310 f n) (hdet : x*z-y*c = 1) :
    RowSystem E (letters310 E S n) S n (counts (marked310 f n)) f where
  packetRows a := matrix310 S n x y c z a.1 a.2
  finalRows g _ := matrix310 S n x y c z g
  basis g u hp b hk := (basis310 f n g u b h₀ hdet hp hk).val


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.marked310
#print axioms Erdos366.Skeleton.Neutral.exact310
#print axioms Erdos366.Skeleton.Neutral.count310
#print axioms Erdos366.Skeleton.Neutral.cells310
#print axioms Erdos366.Skeleton.Neutral.active310
#print axioms Erdos366.Skeleton.Neutral.perm310
#print axioms Erdos366.Skeleton.Neutral.basis310
#print axioms Erdos366.Skeleton.Neutral.system310
