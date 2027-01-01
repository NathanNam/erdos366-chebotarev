import V19Jet
import V19Domain

namespace Erdos366.FiniteImage
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer

variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {ι : Type} {m : ℕ} (τ : ι → Layer.Slot p E) (q : ι → ℕ)
    (P : ℕ) (a : ι → Fin m → (prism p).R E) (F : Coordinates p E m)
    (u : Fin m → Tilt p) (x : Tilt p) (L : ℕ)

abbrev cols (p : Nat.Primes) (E : Type) [Field E] (x : Tilt p) (L m : ℕ) :=
  Col (frameRing p ((prism p).R E) x L) m

abbrev project (p : Nat.Primes) (E : Type) [Field E] (x : Tilt p) (L m : ℕ) :=
  drop (ι:=Fin m) ((p.val:(prism p).R E)^L) (cutoff p ((prism p).R E) x)

def corrections := LinearMap.range ((project p E x L m).comp (inputMap F u))

def enough : Prop :=
  ∀ i, 0 < q i → ∃ n : ℕ, (p.val:ℝ)^(τ i).1 * nu p x ≤
    (n:ℝ) * Real.log p.val ∧ q i+n-1 ≤ L

abbrev readingType :=
  cols p E x L m →ₗ[(prism p).R E] targetQuot τ q x

def reads (ψ : readingType (m:=m) τ q x L) : Prop :=
  ∀ y, ψ (project p E x L m y) = scaledRows τ q P a x y

theorem rows_descend (hx : x ≠ 0) (hL : enough τ q x L) :
    ∃! ψ, reads τ q P a x L ψ := by
  let z := cutoff p ((prism p).R E) x
  have hz (v : targetQuot τ q x) : z • v = 0 := by
    obtain ⟨y,rfl⟩ := (multiples (Target (parameter τ) q) z).mkQ_surjective v
    exact (map_smul (multiples (Target (parameter τ) q) z).mkQ z y).symm.trans
      ((Submodule.Quotient.mk_eq_zero _).mpr ⟨y,rfl⟩)
  obtain ⟨ψ,hψ⟩ := descend ((p.val:(prism p).R E)^L) z
    (scaledRows τ q P a x) (fun _ => target_killed τ q x hx L hL _) (fun _ => hz _)
  refine ⟨ψ,hψ,fun χ hχ => ?_⟩
  apply LinearMap.ext
  intro y
  obtain ⟨w,rfl⟩ := drop_surj _ _ y
  exact (hχ w).trans (hψ w).symm

theorem image_of_corrections (ψ : readingType (m:=m) τ q x L)
    (hψ : reads τ q P a x L ψ) :
    (corrections F u x L).map ψ = available τ q P a F u x := by
  have hc : ψ.comp (project p E x L m) = scaledRows τ q P a x :=
    LinearMap.ext hψ
  rw [corrections,← LinearMap.range_comp,← LinearMap.comp_assoc,hc]
  rfl

end
end Erdos366.FiniteImage
