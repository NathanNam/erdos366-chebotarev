import J57PolyMap

namespace Erdos366.Chain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MvPolynomial Matrix

variable {ι n R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [Fintype n] [DecidableEq n]

/-- Evaluation at D = 1 retaining the other variables. This is the same
homomorphism as Hermite.atOne. -/
def atOne : MvPolynomial (Option ι) S →+* MvPolynomial ι S :=
  (Polynomial.evalRingHom 1).comp (optionEquivLeft S ι).toRingHom

theorem atOne_C (r : S) : atOne (C r : MvPolynomial (Option ι) S) = C r := by
  change Polynomial.eval 1 (optionEquivLeft S ι (C r)) = _
  rw [optionEquivLeft_C,Polynomial.eval_C]

theorem atOne_some (r : ι) : atOne (X (some r) : MvPolynomial (Option ι) S) = X r := by
  change Polynomial.eval 1 (optionEquivLeft S ι (X (some r))) = _
  rw [optionEquivLeft_X_some,Polynomial.eval_C]

theorem atOne_none : atOne (X none : MvPolynomial (Option ι) S) = 1 := by
  change Polynomial.eval 1 (optionEquivLeft S ι (X none)) = _
  rw [optionEquivLeft_X_none,Polynomial.eval_X]

variable (s : R →+* S) (a t : ℕ → n → S) (u : n → S)

/-- Spectral 4403–4411 as one vector of polynomials, with D indexed by
none. Both the inputs and their conjugates are supplied over S. -/
def poly (ps : Program ι n R) : n → MvPolynomial (Option ι) S :=
  output (C.comp s) (fun i => X (some i)) (X none)
    (fun j => C ∘ a j) (fun j => C ∘ t j) (C ∘ u) ps

theorem poly_eval (ps : Program ι n R) (f : S →+* T) (z : ι → T) (D : T) :
    eval₂ f (Option.elim' D z) ∘ poly s a t u ps =
      output (f.comp s) z D (fun j => f ∘ a j) (fun j => f ∘ t j) (f ∘ u) ps := by
  let h := eval₂Hom f (Option.elim' D z)
  have hc : h.comp (C.comp s) = f.comp s := by
    ext r
    simp only [h,RingHom.comp_apply,coe_eval₂Hom,eval₂_C]
  have hv : h ∘ (fun i => X (some i)) = z := by
    funext i
    simp only [h,Function.comp_apply,coe_eval₂Hom,eval₂_X]
    rfl
  have hd : h (X none) = D := by
    simp only [h,coe_eval₂Hom,eval₂_X]
    rfl
  have hvect (v : n → S) : h ∘ (C ∘ v) = f ∘ v := by
    funext i
    simp only [h,Function.comp_apply,coe_eval₂Hom,eval₂_C]
  change h ∘ poly s a t u ps = _
  rw [poly,output_map,hc,hv,hd]
  simp only [hvect]

/-- Undeformed sensor in the original phase variables, in the same
order and with the same input indexing as output. -/
def original : List (n → ι) → n → MvPolynomial ι S
  | [] => C ∘ u
  | e :: es => (C ∘ a es.length) + diagonal (X ∘ e) *ᵥ original es

theorem output_one (σ : R →+* MvPolynomial ι S) (ps : Program ι n R)
    (t' : ℕ → n → MvPolynomial ι S) :
    output σ X 1 (fun j => C ∘ a j) t' (C ∘ u) ps = original a u (ps.map Prod.fst) := by
  induction ps with
  | nil => rfl
  | cons step ps ih =>
    obtain ⟨e,B⟩ := step
    rw [output,act,ih,sub_self,zero_smul,add_zero,List.map_cons,original,List.length_map]

/-- Spectral 4412–4415. The specialization is a polynomial identity
for arbitrary inputs, programs and coefficient extension maps. -/
theorem poly_one (ps : Program ι n R) :
    atOne ∘ poly s a t u ps = original a u (ps.map Prod.fst) := by
  have hv : (atOne : MvPolynomial (Option ι) S →+* MvPolynomial ι S) ∘
      (fun i => X (some i)) = X := funext atOne_some
  have hvect (v : n → S) : (atOne : MvPolynomial (Option ι) S →+* MvPolynomial ι S) ∘
      (C ∘ v) = C ∘ v := funext (fun i => atOne_C (v i))
  rw [poly,output_map,hv,atOne_none]
  simp only [hvect]
  exact output_one a u _ ps _

end
end Erdos366.Chain
