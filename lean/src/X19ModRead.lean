import X19ModO
import X19Source

namespace Erdos366.Diagonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {s : Set ℝ} {l d : ℕ}
    (B : Frame Z (l+1) d s) (I : Sector) {x : Tilt v.resPrime}

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {ι : Type} [Fintype ι] {m : ℕ} (τ : ι → Layer.Slot v.resPrime E) (q : ι → ℕ)
    (P : ℕ) (a : ι → Fin m → 𝓞 E) (M : Matrix (Fin m) (Fin m) (𝓞 E))
    (F : Coordinates v.resPrime E m) (t : Fin m → Tilt v.resPrime)

variable (he : nu v.resPrime x ∈ Icc 0 (ceiling v.resPrime (l+1) d))
    (hle : ∀ j, nu v.resPrime (t j) ≤ nu v.resPrime x)

local notation "N" => v.resPrime.val ^ (l+1)

def rowsOver (p : Nat.Primes) {E : Type} [Field E] [NumberField E]
    {ι : Type} {m : ℕ} (A : ι → Fin m → 𝓞 E) (i : ι) (j : Fin m) :=
  (prism p).const E (A i j)

def flagO (E : Type) [Field E] [NumberField E] (n : ℕ) {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (𝓞 E)) :
    (Fin m → ModO E n) →+ (Fin m → ModO E n) :=
  (M.map (modO n)).mulVecLin.toAddMonoidHom

def rowO (E : Type) [Field E] [NumberField E] (n : ℕ) {m : ℕ}
    (a : Fin m → 𝓞 E) : (Fin m → ModO E n) →+ ModO E n where
  toFun y := ∑ j, modO n (a j) * y j
  map_zero' := by simp
  map_add' y z := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]

/-- Pull the product of the lower masters to literal inputs and read
it on the flag matrix reduced modulo the same power. -/
def modFlag (b : Plane) :=
  ((Probe.pi (fun j => (multi Z E (low B I t he hle j)).raw.shift b)).pull b
    (literalVec Z E (l+1) m)).pull b (fun _ => flagO E (v.resPrime.val ^ (l+1)) M)

/-- Every scalar observation is restricted to the literal ring before
the original row is applied. The fixed origin also covers an empty list. -/
def modList (b : Plane) (rows : List ι) :=
  rows.foldr (fun i R => R ⊔ (((jetProbe B I (τ i).1 (τ i).2 (q i) he).raw.shift b).pull b
    (overLit Z E (l+1))).pull b (fun _ => rowO E (v.resPrime.val ^ (l+1)) (a i))) (Probe.tap b)

omit [IsGalois ℚ E] in
theorem mod_flag_eq
    (hM : LinearMap.toMatrix' F.symm.toLinearMap = M.map ((prism v.resPrime).const E))
    (b : Plane) :
    (flagProbe B I F t he hle b).pull b (literalVec Z E (l+1) m) =
      modFlag B I M t he hle b :=
  pull_square b _ _ _ _ (fun _ => flagO E (v.resPrime.val ^ (l+1)) M) (literal_forward Z (l+1) d F M hM)

omit [Fintype ι] in
theorem mod_list_eq (b : Plane) (rows : List ι) :
    (listProbe B I τ q (rowsOver v.resPrime a) he b rows).pull b
        (literalVec Z E (l+1) m) =
      modList B I τ q a he b rows := by
  unfold listProbe modList
  refine pull_list b _ _ _ _ _ (Probe.pull_tap _ _) ?_ rows
  intro i
  exact pull_square b _ _ _ _ (fun _ => rowO E (v.resPrime.val ^ (l+1)) (a i)) (literal_row Z (l+1) d (a i))

end
end Erdos366.Diagonal
