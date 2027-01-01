import R18Axes
import R18Grid

namespace Erdos366.Split
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer Erdos366.Flag
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι κ : Type} {m n : ℕ}

variable (a : ι → Fin m → ((prism p).R E)) (c : κ → Fin m → ((prism p).R E)) (b : κ → Fin n → ((prism p).R E))
    (F : Coordinates p E m) (G : Coordinates p E n)
    (u : Fin m → Tilt p) (v : Fin n → Tilt p)

omit [NumberField E] in
theorem diagonal_taps (x : Col ((prism p).R E) m) (y : Col ((prism p).R E) n) :
    taps (fun j => cutoff p ((prism p).R E) (Fin.append u v j)) (Fin.append x y) =
      Fin.append (taps (fun j => cutoff p ((prism p).R E) (u j)) x) (taps (fun j => cutoff p ((prism p).R E) (v j)) y) := by
  funext j
  change cutoff p ((prism p).R E) (Fin.append u v j) * Fin.append x y j = _
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · simp only [Fin.append_left]; rfl
  · simp only [Fin.append_right]; rfl

omit [NumberField E] in
theorem diagonal_apply (x : Col ((prism p).R E) m) (y : Col ((prism p).R E) n) :
    diagonal F G (taps (fun j => cutoff p ((prism p).R E) (Fin.append u v j)) (Fin.append x y)) =
      Fin.append (F (taps (fun j => cutoff p ((prism p).R E) (u j)) x))
        (G (taps (fun j => cutoff p ((prism p).R E) (v j)) y)) := by
  rw [diagonal_taps]
  let d := taps (fun j => cutoff p ((prism p).R E) (u j)) x
  let e := taps (fun j => cutoff p ((prism p).R E) (v j)) y
  change (axes ((prism p).R E) m n).symm ((F.prodCongr G) ((axes ((prism p).R E) m n) ((axes ((prism p).R E) m n).symm (d,e)))) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

omit [NumberField E] in
theorem triangular_apply (x : Col ((prism p).R E) m) (y : Col ((prism p).R E) n) :
    corrected (triangle a c b) (diagonal F G) (Fin.append u v) (Fin.append x y) =
      Sum.elim (corrected a F u x) (corrected c F u x + corrected b G v y) := by
  simp only [corrected, Layer.shifted, LinearMap.comp_apply, LinearEquiv.coe_coe, diagonal_apply]
  funext i
  cases i with
  | inl i =>
    simp only [triangle,rowMap,LinearMap.coe_mk,AddHom.coe_mk,Sum.elim_inl,dot,Pi.zero_apply,
      zero_mul,Finset.sum_const_zero,add_zero]
  | inr j =>
    simp only [triangle,rowMap,LinearMap.coe_mk,AddHom.coe_mk,Sum.elim_inr,dot,Pi.add_apply]

variable [IsGalois ℚ E] (τ : ι → Layer.Slot p E) (σ : κ → Layer.Slot p E)
    (q : ι → ℕ) (r : κ → ℕ)

def targetPair :
    Target (parameter (Sum.elim τ σ)) (Sum.elim q r) ≃ₗ[((prism p).R E)]
      (Target (parameter τ) q × Target (parameter σ) r) where
  toFun z := (fun i => z (.inl i), fun j => z (.inr j))
  invFun w := fun i => Sum.rec (motive := fun z => Trunc (parameter (Sum.elim τ σ) z)
    (Sum.elim q r z)) w.1 w.2 i
  left_inv _ := funext (fun i => by cases i <;> rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem request_pair (x : Col ((prism p).R E) m) (y : Col ((prism p).R E) n) :
    targetPair τ σ q r (requests (parameter (Sum.elim τ σ))
      (corrected (triangle a c b) (diagonal F G) (Fin.append u v))
      (Sum.elim q r) (Fin.append x y)) =
    (requests (parameter τ) (corrected a F u) q x,
      requests (parameter σ) (corrected c F u) r x +
      requests (parameter σ) (corrected b G v) r y) := by
  simp only [requests,LinearMap.comp_apply,triangular_apply,← map_add]
  rfl

end
end Erdos366.Split
