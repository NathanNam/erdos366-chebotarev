module
public import OAI.NumberTheory.ABC.Witt.Shape
import all OAI.NumberTheory.ABC.Witt.Basic
public import Mathlib.RingTheory.WittVector.Frobenius

public section
namespace Erdos366.Rho
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Beal.Profile
open MvPolynomial
variable {p n l : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

theorem on_teich (r : R) :
    WittVector.frobenius (WittVector.teichmuller p r) = WittVector.teichmuller p (r^p) :=
  W.frob_teich r

theorem frob_natural (φ : R →+* S) (x : WittVector p R) :
    WittVector.map φ (WittVector.frobenius x) =
    WittVector.frobenius (WittVector.map φ x) := by
  ext i
  rw [WittVector.map_coeff,WittVector.coeff_frobenius,WittVector.coeff_frobenius,
    map_aeval,aeval_eq_eval₂Hom]
  exact eval₂Hom_congr (RingHom.ext_int _ _) (by funext i; rw [WittVector.map_coeff]) rfl

theorem aux_dep (p n : ℕ) (x y : ℕ → R) (h : ∀ i ≤ n+1, x i = y i) :
    aeval x (WittVector.frobeniusPolyAux p n) = aeval y (WittVector.frobeniusPolyAux p n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [WittVector.frobeniusPolyAux_eq]
    simp only [map_sub,aeval_X,map_sum,map_mul,map_pow,aeval_C]
    rw [h (n+1) le_rfl]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hil := Finset.mem_range.mp hi
    rw [show x i = y i from h _ (by omega),ih i hil (fun j hj => h j (by omega))]

theorem frob_dep (x y : WittVector p R) (h : ∀ i ≤ n+1, x.coeff i = y.coeff i) :
    (WittVector.frobenius x).coeff n = (WittVector.frobenius y).coeff n := by
  rw [WittVector.coeff_frobenius,WittVector.coeff_frobenius,WittVector.frobeniusPoly]
  simp only [map_add,map_pow,aeval_X,map_mul,aeval_C,h n (by omega),aux_dep p n _ _ h]

end
end Erdos366.Rho
