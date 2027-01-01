import SK1771End
import SK1772End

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


open Erdos366.FixedTaps WindowPrice
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open scoped NumberField BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
variable {X V : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
  {f : X → V} {P : Plane} {D : ℝ}
omit [IsGalois ℚ E]

theorem sloped1773 (E : Type) [Field E] [NumberField E] [Fintype V] [Nonempty V]
    (ht : A.Typed I f)
    (budget : (I.w {0,P} - I.dot 0) * Real.log (Fintype.card V) ≤ D)
    (ε : ℝ) (he : 0 < ε) :
    ∃ U : Test E A, U.Taps ∧
      ∀ {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ),
      (U.read Z).UB ⊥ (Asymptotic.const Z.U ((Module.finrank ℚ E : ℝ) * D + ε)) ∧
      ∀ s : ℝ, 0 ≤ s →
        (Read.tap (s • P) (fun _ => f) : Read Z.series (fun _ => A)) ≤
          (U.scale s).read Z := by
  let R := (Module.finrank ℚ E : ℝ)
  let L₀ := Real.log (Fintype.card V)
  have hr : 0 ≤ R := Nat.cast_nonneg _
  have hl : 0 ≤ L₀ := Real.log_natCast_nonneg _
  have hrl : 0 ≤ R * L₀ := mul_nonneg hr hl
  obtain ⟨p,d₀,hp,hd,cov,bd⟩ := rectangles1771 I P (ε/(R*L₀+1)) (by positivity)
  obtain ⟨q,hq⟩ := encode1772 (E:=E) ht
  refine ⟨patch1772 q p d₀,tapList1772 q p d₀,?_⟩
  intro v κ Z
  refine ⟨(charge1772 q Z p d₀ hp hd).weaken ?_,fun _ hs =>
    covered1772 q Z p d₀ hp (fun J hJ r hr => (le_max_right _ _).trans (cov J hJ r hr)) hs⟩
  apply (Asymptotic.const_strictMono (u:=Z.U)).monotone
  rw [hq]
  have small : ε/(R*L₀+1) * (R*L₀) ≤ ε := by
    refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (by positivity : 0 ≤ ε/(R*L₀+1))) ?_
    rw [div_mul_cancel₀ _ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right bd hrl)
  rw [add_mul]
  exact add_le_add (by
    change (I.w {0,P} - I.dot 0) * (R*L₀) ≤ R*D
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left budget hr) small

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sloped1773
