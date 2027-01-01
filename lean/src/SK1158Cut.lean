import SK1158Mode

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


open Real Finset Gauss PowerPrice
open scoped BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 55000

variable {F K X S : Type} [Field F] [Field K] {ι : S → Type}
    [Fintype S] [∀ s, Fintype (ι s)] [Fintype X] [Nonempty X]
    (R : Rig F X ι) (b : ℕ) (hb : 0 < b) (hsize : b^2 ≤ Nat.card X)

def cut1158 (pos : 0 < b) (size : b^2 ≤ Nat.card X) : Trial F (Var X ι) X where
  env := R.trial.env
  tap := R.trial.tap
  S := S
  idx _ := Fin (b^2)
  site := R.trial.site
  coeff s k := R.trial.coeff s (Fin.castLE size k)
  sep := R.trial.sep
  unit := by
    intro s
    exact ⟨⟨0,pow_pos pos 2⟩,fun u => by simp [Rig.trial,PowerPrice.mark]⟩
  integral := fun s k u => R.trial.integral s (Fin.castLE size k) u

theorem cutArch1158 {J : Type} [Fintype J] (e : K →+* F)
    (radius : (K →+* ℂ) → Var X ι → ℝ) (B : (K →+* ℂ) → ℝ)
    (sign : J → Var X ι → Bool) (h : R.trial.Arch e radius B sign) :
    (cut1158 R b hb hsize).Arch e radius B sign := by
  intro σ z hz
  obtain ⟨f,hf,hB⟩ := h σ z hz
  exact ⟨f,fun j x k => hf j x (fun s => Fin.castLE hsize (k s)),hB⟩

theorem count1158 :
    log (Nat.card (cut1158 R b hb hsize).gears.idx)/2 = Fintype.card S * log b := by
  change log (Nat.card (S → Fin (b^2)))/2 = _
  simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log_pow]
  ring

theorem value1158 (σ : F →+* ℂ) (z : Var X ι → ℂ) (s : S) (k : Fin (b^2)) (u : X) :
    MvPolynomial.eval₂Hom σ z ((cut1158 R b hb hsize).coeff s k u) =
    PowerPrice.mark z s (Fin.castLE hsize k) * R.signal σ (sig z) s u ^ k.val :=
  R.trial_eval σ z s (Fin.castLE hsize k) u

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cut1158
#print axioms Erdos366.Skeleton.Neutral.cutArch1158
#print axioms Erdos366.Skeleton.Neutral.count1158
#print axioms Erdos366.Skeleton.Neutral.value1158
