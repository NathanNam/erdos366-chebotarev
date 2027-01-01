import SK298End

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


open Gauss Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators
variable {F B ν X : Type} [Field F] [Field B]
  (Y : Gauss.Trial F ν X) (j₀ : ∀ s, Y.idx s) (hj : ∀ s x, Y.coeff s (j₀ s) x = 1)
  (U : Finset ν) (m : ℕ)

open Erdos366.Prices.Cut
open OAI.NumberTheory.Transcendence.Tensor
set_option maxHeartbeats 8500000

open OAI.NumberTheory.Transcendence
open scoped BigOperators

theorem extend301 (φ : F →+* B) :
    extend197 φ (shield297 Y j₀ hj U m) =
      shield297 (extend197 φ Y) j₀
        (fun s x => (congrArg (MvPolynomial.map φ) (hj s x)).trans (map_one _)) U m := by
  have h (s : Y.S) (j : Y.idx s) :
      MvPolynomial.map φ (mult297 Y j₀ U m s j) =
        mult297 (extend197 φ Y) j₀ U m s j := by
    change MvPolynomial.map φ (if j = j₀ s then 1 else mask297 U m) =
      if j = j₀ s then 1 else mask297 U m
    split <;> simp [mask297]
  have he :
      (fun s j x => MvPolynomial.map φ (mult297 Y j₀ U m s j * Y.coeff s j x)) =
      (fun s j x => mult297 (extend197 φ Y) j₀ U m s j * MvPolynomial.map φ (Y.coeff s j x)) :=
    funext fun s => funext fun j => funext fun x => by rw [map_mul,h]
  unfold shield297 extend197
  congr 1

theorem model301 (φ : F →+* B) (T : Trial B ν X) (e : extend197 φ Y = T)
    (k : ∀ s, T.idx s) (hk : ∀ s x, T.coeff s (k s) x = 1) :
    ∃ (i : ∀ s, Y.idx s) (hi : ∀ s x, Y.coeff s (i s) x = 1),
      ∀ (V : Finset ν) (n : ℕ),
        extend197 φ (shield297 Y i hi V n) = shield297 T k hk V n := by
  subst T
  have h : ∀ s x, Y.coeff s (k s) x = 1 := by
    intro s x
    apply MvPolynomial.map_injective φ φ.injective
    rw [map_one]
    exact hk s x
  exact ⟨k,h,fun V n => extend301 Y k h V n φ⟩

theorem descent301 {K : Type} [Field K] [NumberField K] [Finite X]
    (T : Trial (AlgebraicClosure K) ν X) (k : ∀ s, T.idx s)
    (hk : ∀ s x, T.coeff s (k s) x = 1) (Z : Finset (AlgebraicClosure K)) :
    ∃ F : IntermediateField K (AlgebraicClosure K), FiniteDimensional K F ∧
      (∀ z ∈ Z, z ∈ F) ∧ ∃ Y : Trial F ν X, extend197 F.val.toRingHom Y = T ∧
      ∃ (i : ∀ s, Y.idx s) (hi : ∀ s x, Y.coeff s (i s) x = 1),
        ∀ (V : Finset ν) (n : ℕ),
          extend197 F.val.toRingHom (shield297 Y i hi V n) = shield297 T k hk V n := by
  obtain ⟨F,hF,hZ,Y,he⟩ := descent210 T Z
  exact ⟨F,hF,hZ,Y,he,model301 Y F.val.toRingHom T he k hk⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.extend301
#print axioms Erdos366.Skeleton.Neutral.model301
#print axioms Erdos366.Skeleton.Neutral.descent301
