import CN11Final
import AV76Code
namespace Erdos366.LinearGate
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange Erdos366.TapPrice Erdos366.Projection
open Erdos366.MixedGate Erdos366.RemovalGate
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open scoped Classical
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {α : Type} {u : Ultrafilter α} {T : Series u} {β : Type}
    {I J B C : Sector} {r H : ℝ} {t : Tree β Unit}

variable {R ι : Type} [CommRing R]

theorem residues (B : Vec ι ≃+ R) (n : ℕ) (x y : R) :
    Ideal.Quotient.mk (Ideal.span {(n:R)}) x =
      Ideal.Quotient.mk (Ideal.span {(n:R)}) y ↔
    ∀ i, (B.symm x i : ZMod n) = (B.symm y i : ZMod n) := by
  rw [Ideal.Quotient.eq,Ideal.mem_span_singleton]
  have h : (∀ i, (B.symm x i : ZMod n) = (B.symm y i : ZMod n)) ↔
      ∀ i, (n:ℤ) ∣ B.symm (x-y) i := by
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd,map_sub,Pi.sub_apply,
      Int.cast_sub,sub_eq_zero]
  rw [h]
  constructor
  · rintro ⟨z,hz⟩ i
    refine ⟨B.symm z i,?_⟩
    rw [hz,← nsmul_eq_mul,map_nsmul,Pi.smul_apply,nsmul_eq_mul]
  · intro hh
    choose a ha using hh
    refine ⟨B a,B.symm.injective ?_⟩
    rw [← nsmul_eq_mul,map_nsmul,AddEquiv.symm_apply_apply]
    exact funext fun i => by rw [Pi.smul_apply,nsmul_eq_mul,ha]

theorem finite_mod [Finite ι] (B : Vec ι ≃+ R) (n : ℕ) [NeZero n] :
    Finite (R ⧸ Ideal.span {(n:R)}) := by
  let q := Ideal.Quotient.mk (Ideal.span {(n:R)})
  let v := Function.surjInv (Ideal.Quotient.mk_surjective (I := Ideal.span {(n:R)}))
  have right : Function.RightInverse v q := Function.rightInverse_surjInv _
  refine Finite.of_injective (fun x i => (B.symm (v x) i : ZMod n)) ?_
  intro x y h
  exact (right x).symm.trans (((residues B n _ _).mpr (congrFun h)).trans (right y))

/-- One quotient chosen from the finite range, with no restriction on its primes. -/
theorem separating [Finite ι] (B : Vec ι ≃+ R) {S : Set R} (h : S.Finite) :
    ∃ (F : Type) (_ : CommRing F) (_ : Finite F) (φ : R →+* F), S.InjOn φ := by
  let _ := h.to_subtype
  obtain ⟨n,hn,k⟩ := Erdos366.Literal.finite_table (fun x : S => B.symm x.val)
  let _ : NeZero n := ⟨by omega⟩
  refine ⟨_,_,finite_mod B n,Ideal.Quotient.mk (Ideal.span {(n:R)}),?_⟩
  intro x hx y hy eq
  exact B.symm.injective (k ⟨x,hx⟩ ⟨y,hy⟩ ((residues B n x y).mp eq))


end
end Erdos366.LinearGate
