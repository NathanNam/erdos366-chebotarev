import SK1638Pair
import SK232Taps
import SK232Prior
import SK228Invert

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
open scoped NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 680000
set_option maxRecDepth 12500
variable (p : Plan d G) {C D Y : Type} [Fintype C] [Fintype D] [Fintype Y]
  (j : Y → Alphabet d) (e : C ⊕ D ≃ Y)
  (pr : Finset Nat.Primes) (l : ℕ) (z : ℝ)
  {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
local notation "All" => restrictTo d p j
local notation "Left" => restrictTo d p (j ∘ fun c => e (Sum.inl c))
local notation "Right" => restrictTo d p (j ∘ fun b => e (Sum.inr b))

def middle1638 {I : Type} [Fintype I] (r : Readings E I G)
    (u : Finset Nat.Primes) (k : ℕ) (t : ℝ) : Test E r.env :=
  base r u k + extension r (1 : Matrix I I (𝓞 E)) (fun _ => t)

theorem base1638 {I : Type} [Fintype I] (r : Readings E I G) :
    base r pr l = prior228 r pr l + extension r (1 : Matrix I I (𝓞 E)) (fun _ => 0) := by
  have hid (i : I) : (1 : Matrix I I (𝓞 E)) i = (fun j => if i = j then 1 else 0) := by
    funext j
    exact Matrix.one_apply
  simp only [base, prior228, ground, extension, hid, add_zero]

theorem taps1638 :
    (extension (All) (1 : Matrix Y Y (𝓞 E)) (fun _ => z)).read Z =
      ((extension (Left) (1 : Matrix C C (𝓞 E)) (fun _ => z)).pull
        (local232 d p j (fun c => e (Sum.inl c))) +
       (extension (Right) (1 : Matrix D D (𝓞 E)) (fun _ => z)).pull
        (local232 d p j (fun b => e (Sum.inr b)))).read Z := by
  have hi : Function.Bijective (1 : Matrix C C (𝓞 E)).mulVec := by
    simpa only [show (1 : Matrix C C (𝓞 E)).mulVec = id from
      funext fun _ => Matrix.one_mulVec _] using (Function.bijective_id (α := C → 𝓞 E))
  have step := paddedTaps232 d p j e (1 : Matrix C C (𝓞 E)) (fun _ => z) (fun _ => z)
  have hs : Sum.elim (fun _ : C => z) (fun _ : D => z) = fun _ => z := by
    funext i
    cases i <;> rfl
  dsimp only at step
  rw [hs] at step
  rw [← invert228 (All) _ (padBijective232 e _ hi) z Z, step]

theorem midpoint1638 :
    (middle1638 (All) pr l z).read Z =
      (((middle1638 (Left) pr l z).read Z).prod
        ((middle1638 (Right) pr l z).read Z)).comap (fun _ => isolate232 d p j e) := by
  rw [← product1638]
  unfold middle1638
  rw [base1638,base1638,base1638,priorSplit232 d p j e]
  rw [Test.read_add,Test.read_add,taps1638 d p j e 0 Z,taps1638 d p j e z Z]
  simp only [map_add, Test.read_add]
  exact (congrArg₂ (· ⊔ ·) (sup_sup_sup_comm _ _ _ _) rfl).trans (sup_sup_sup_comm _ _ _ _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.middle1638
#print axioms Erdos366.Skeleton.Neutral.base1638
#print axioms Erdos366.Skeleton.Neutral.taps1638
#print axioms Erdos366.Skeleton.Neutral.midpoint1638
