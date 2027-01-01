import V19Frame
import V19Action
import V19Join

namespace Erdos366.FiniteImage
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer

open Erdos366.Flag
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {ι : Type} {m : ℕ} (τ : ι → Layer.Slot p E) (q : ι → ℕ)
    (P : ℕ) (a : ι → Fin m → (prism p).R E) (F : Coordinates p E m)
    (u : Fin m → Tilt p) (x : Tilt p) (L : ℕ)

omit [NumberField E] [IsGalois ℚ E] in
/-- V can be constructed on the truncated ring, including when the
basis change is nontrivial. The integral entries are reduced modulo the
same pair of relations as the inputs. -/
theorem correction_basis :
    ∃ B : cols p E x L m ≃ₗ[(prism p).R E] cols p E x L m,
      (∀ y, B (project p E x L m y) = project p E x L m (F y)) ∧
      corrections F u x L =
        LinearMap.range (B.toLinearMap.comp (diagonal
          ((p.val:(prism p).R E)^L) (cutoff p ((prism p).R E) x)
          (fun j => cutoff p ((prism p).R E) (u j)))) := by
  obtain ⟨B,hB⟩ := lower_basis ((p.val:(prism p).R E)^L) (cutoff p ((prism p).R E) x) F
  exact ⟨B,hB,(original_taps _ _ _ F B hB).symm⟩

theorem difference [Fintype ι] (hx : x ≠ 0)
    (ψ : readingType (m:=m) τ q x L) (hψ : reads τ q P a x L ψ) :
    let V := corrections F u x L
    aLength p ((prism p).R E) (cols p E x L m ⧸ (V ⊓ LinearMap.ker ψ)) -
      aLength p ((prism p).R E) (cols p E x L m ⧸ V) =
      aLength p ((prism p).R E) (V.map ψ) ∧
    aLength p ((prism p).R E) (V.map ψ) =
      nu p x * ∑ i, (q i : ℝ) - finiteCost τ q P a F u x := by
  let _ := slot_free (prism p) E
  let _ := slot_finite (prism p) E
  obtain ⟨r,hr⟩ := frame_refined ((prism p).R E) x hx L m
  obtain ⟨⟨c,hc⟩,_,he⟩ := jet_length τ q P a F u x hx
  rw [← image_of_corrections τ q P a F u x L ψ hψ] at hc he
  exact ⟨(correction_length (corrections F u x L) ψ hr (range_fg _) hc).2,
    eq_sub_of_add_eq he⟩

end
end Erdos366.FiniteImage
