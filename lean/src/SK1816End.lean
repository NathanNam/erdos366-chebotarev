import SK1815End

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


open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.RunFactors
open Erdos366.DigitPrice Erdos366.DigitLifts
open scoped NumberField
set_option maxHeartbeats 1400000
set_option maxRecDepth 10500
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]
omit [IsGalois ℚ E] [Fintype ι]

variable (sp : Split E p) (w : ι ≃ PPlace E p) (g : Gal(E/ℚ)) (D : ι → ZMod p → 𝓞 E)

def prefix1816 (s : Finset ι) (x : 𝓞 E) (a : ι → ZMod p) : 𝓞 E :=
  p * x + ∑ j ∈ s, D j (a j)

theorem read1816
    (hd : ∀ i j a, coord sp (w j) g (D i a) = if i = j then a else 0)
    (s : Finset ι) (x : 𝓞 E) (a : ι → ZMod p) (j : ι) :
    coord sp (w j) g (prefix1816 D s x a) = if j ∈ s then a j else 0 := by
  simp only [prefix1816,map_add,map_mul,map_natCast,ZMod.natCast_self,zero_mul,zero_add,map_sum,hd]
  simp [Finset.sum_ite_eq']

theorem unique1816
    (hd : ∀ i j a, coord sp (w j) g (D i a) = if i = j then a else 0)
    (s : Finset ι) (x y : 𝓞 E) (a b : ι → ZMod p) :
    prefix1816 D s x a = prefix1816 D s y b ↔ x = y ∧ ∀ j ∈ s, a j = b j := by
  constructor
  · intro h
    have same : ∀ j ∈ s, a j = b j := by
      intro j hj
      have eq := congrArg (coord sp (w j) g) h
      simpa only [read1816 sp w g D hd,ite_eq_left hj] using eq
    refine ⟨?_,same⟩
    have es : (∑ i ∈ s, D i (a i)) = ∑ i ∈ s, D i (b i) :=
      Finset.sum_congr rfl fun i hi => congrArg _ (same i hi)
    unfold prefix1816 at h
    rw [es] at h
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) (add_right_cancel h)
  · rintro ⟨rfl,h⟩
    exact congrArg ((p : 𝓞 E) * x + ·) (Finset.sum_congr rfl (fun i hi => congrArg (D i) (h i hi)))

theorem append1816
    (hd : ∀ i j a, coord sp (w j) g (D i a) = if i = j then a else 0)
    (s : Finset ι) (x : 𝓞 E) (a : ι → ZMod p) (j : ι) (hj : j ∉ s) :
    let z := prefix1816 D s x a
    let z' := prefix1816 D (insert j s) x a
    coord sp (w j) g z = 0 ∧ coord sp (w j) g z' = a j ∧
    z' - D j (coord sp (w j) g z') = z := by
  dsimp only
  rw [read1816 sp w g D hd,read1816 sp w g D hd,ite_eq_right hj,
    ite_eq_left (Finset.mem_insert_self ..)]
  refine ⟨rfl,rfl,?_⟩
  simp only [prefix1816,Finset.sum_insert hj]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.prefix1816
#print axioms Erdos366.Skeleton.Neutral.read1816
#print axioms Erdos366.Skeleton.Neutral.unique1816
#print axioms Erdos366.Skeleton.Neutral.append1816
