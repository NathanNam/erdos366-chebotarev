import SK262Advice
import SK262Residue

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


open WindowPrice Finset
open scoped BigOperators
omit [IsGalois ℚ E]
set_option maxHeartbeats 7200000

variable {C : Type} [Fintype C] (r : Readings E C G) (pr : Finset Nat.Primes) (l : ℕ)

def rate262 (W : (E →+* ℂ) → ℝ) (p : ℕ) : ℝ :=
  ∑ φ, (max 0 (W φ - Real.log p) + 7)

theorem literal262 {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
    (a : Fin r.A) (b : Fin (batch G)) (m : C → 𝓞 E)
    (X : Read Z.series (fun _ => r.env)) {s t : ℝ}
    (W : (E →+* ℂ) → ℝ) (hst : s ≤ t) (ht : t ≤ (G:ℝ)^250)
    (hpr : (prefixes r pr l).read Z ≤ X)
    (hs : Read.tap (up s) (fun _ => signal r a b m) ≤ X)
    (hm : ∀ φ : E →+* ℂ, (𝔼 x, ‖φ (signal r a b m x)‖^2) ≤ Real.exp (W φ)^2) :
    (X ⊔ Read.tap (up t) (fun _ => signal r a b m)).cost - X.cost ≤
      Asymptotic.const Z.U (r.out.mass * (t-s) * rate262 W (modulus pr l)) := by
  have hp := modulusPositive pr l
  let f := signal r a b m
  have h := floor213 (A:=r.env) (J:=r.out) Z.series f hp.ne'
    (fun x => modO (modulus pr l) (f x)) (fun _ _ => 0)
    (fun _ _ he => divisible262 f he)
    (fun φ => max 0 (W φ - Real.log (modulus pr l))) hst (fun _ => le_max_left _ _)
    (fun φ => (literal r a b m).typed.post
      (fun z => φ (z : E) / (modulus pr l : ℂ) - 0))
    (fun φ => residue262 f hp φ (hm φ))
  have hb := h.mono le_rfl (sup_le hs ((advice262 r pr l Z a b m ht).trans hpr))
  have hc := (hb.sup_left X).cost
  rw [sup_idem] at hc
  exact sub_le_iff_le_add'.mpr hc

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rate262
#print axioms Erdos366.Skeleton.Neutral.literal262
