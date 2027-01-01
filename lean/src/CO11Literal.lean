import CO11Compare
import CO11Separate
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
variable {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] {Γ : Ctx T P} {Δ : Ctx T Q}
    {j : ∀ i, Q i → P i} {F : Type} [CommRing F] [Finite F]

variable {R : Type} [CommRing R] {x y : β → ∀ i, P i → R} {z w : ∀ i, P i → R}

omit [Finite F] in
theorem weight_map (φ : R →+* F) (p : β → R) (t : Tree β Unit) :
    weight (φ ∘ p) t = φ (weight p t) := by
  induction t with
  | leaf => rfl
  | node _ _ _ _ l k => rw [weight,weight,l,k,map_mul]

omit [Finite F] in
theorem stocks_map (φ : R →+* F) (h : Stocks Γ x t) :
    Stocks Γ (fun n i => φ ∘ x n i) t := by
  induction t with
  | leaf J l =>
    have a : Floor Γ J (x l) := h
    exact ⟨a.1.mono fun _ hi _ _ e => congrArg φ (hi e),a.2.map fun _ => φ⟩
  | node _ _ _ _ il ik => exact ⟨il h.1,ik h.2⟩

/-- The modulus is selected after both ranges have been fixed. The old
and new shadow comparisons apply to that same quotient, without assuming
the quotient image of any multiplier is a unit. -/
theorem literal {ι : Type} [Finite ι] (B : Vec ι ≃+ R)
    {d₀ : α → ℝ} (hd : Tendsto d₀ (u : Filter α) atTop)
    (p : β → R) (ht : Ordered I t) (ox : Stocks Γ x t) (ny : Stocks Γ y t)
    (d : ∀ l, Γ.At (X := fun _ => R) (fun _ => up H)
      (fun i b => y l i b - p l*x l i b))
    {h : ℝ} (wo : Shadow Γ I x t h w) (zn : Shadow Γ I y t h z)
    (hr : 0 ≤ r) (rh : r ≤ h) (bd : r*3^depth t ≤ H) :
    Γ.At (X := fun _ => R) (fun _ => up r)
      (fun i s => z i s - weight p t*w i s) := by
  obtain ⟨A,fa,ha⟩ := wo
  obtain ⟨C,fc,hc⟩ := zn
  let S := (fun e : R × R => e.1 - weight p t * e.2) '' (C ×ˢ A)
  have fs : S.Finite := (fc.prod fa).image _
  have mem (i : α) (v : P i) : z i v - weight p t*w i v ∈ S :=
    ⟨(z i v,w i v),⟨hc.2.2.1 i v,ha.2.2.1 i v⟩,rfl⟩
  obtain ⟨F,cf,ff,φ,inj⟩ := separating B fs
  have d' (l : β) : Γ.At (X := fun _ => F) (fun _ => up H)
      (fun i b => φ (y l i b) - φ (p l)*φ (x l i b)) := by
    simp only [← map_mul,← map_sub]
    exact (d l).map fun _ => φ
  have h := compared hd (φ ∘ p) ht (stocks_map φ ox) (stocks_map φ ny) d'
    (ha.2.2.2 (fun _ => φ) r hr rh) (hc.2.2.2 (fun _ => φ) r hr rh) hr bd
  apply h.of_factors
  filter_upwards with i
  intro a b e
  apply inj (mem i a) (mem i b)
  rw [map_sub,map_sub,map_mul,map_mul,← weight_map]
  exact e


end
end Erdos366.LinearGate
