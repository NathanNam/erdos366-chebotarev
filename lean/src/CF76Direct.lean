import CF76Common
import CF76Sheet
import CF76Factor
namespace Erdos366.DualGate
open Erdos366.OmitGate
open Erdos366.MixedGate
open Erdos366.Projection Erdos366.RegisterGate
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

open Erdos366.RawPacket Erdos366.LeafScale Erdos366.ShadowAngles Erdos366.ShadowGate
open Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.FiniteShadow Erdos366.MomentProof
open Erdos366.BillGate
set_option maxRecDepth 7000
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
variable {κ ρ β : Type} [Fintype κ] [Fintype ρ]
    {R : κ → Type} [∀ a, Ring (R a)] {I : Sector} {t : Tree β Unit}
    {L e G : ℕ} {s : ℝ}
    {z : ∀ a, β → ∀ i, P i → R a} {y : ∀ a i, Q i → R a}
    {σ : ρ → κ} {k : ∀ i, D i → P i} {v : ∀ b i, D i → R (σ b)}

/-- Compare the actual readings. A label carries an additive form, a
target at each site and a depth. It can occur repeatedly. -/
def Direct (t : Tree β Unit) (L e G : ℕ) (s : ℝ)
    (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (y : ∀ a i, Q i → R a)
    (σ : ρ → κ) (Ξ : Ctx T D) (k : ∀ i, D i → P i) (v : ∀ b i, D i → R (σ b)) : Prop :=
  ∀ {Λ : Type} [Finite Λ] {A : Λ → α → Type} [∀ l i, AddCommGroup (A l i)]
    (g : ∀ l i, (∀ b, R (σ b)) →+ A l i), (∀ l i, Admits (A l i)) →
    ∀ h : ℝ, 0 ≤ h → h ≤ s*marker G →
    ∀ a : Λ → ℝ, (∀ l, 0 ≤ a l ∧ a l ≤ h) →
    ∀ q : List (Request T P ⊕ Λ),
    Removal L e G (Fintype.card κ) (Fintype.card ρ) (s*(batch G : ℝ)*(rootSector t).mass)
      (billOf T g a q Δ j (fun i c b => y (σ b) i c) -
       billOf T g a q Ξ k (fun i d b => v b i d))

theorem direct_of_finite {ι : κ → Type} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
    (basis : ∀ a, Vec (ι a) ≃+ R a)
    (hc : Comparisons Γ I z t L e G s Δ j y σ Ξ k v) :
    Direct t L e G s Δ j y σ Ξ k v := by
  intro Λ _ A _ g ok h hp hh a ha q
  let left := fun i (c : Q i) b => y (σ b) i c
  let right := fun i (d : D i) b => v b i d
  obtain ⟨F,fF,rF,φ,B,fB,gB,w,both⟩ := factor basis σ g ok
    (Y := fun i => Q i ⊕ D i) (fun i => Sum.elim (left i) (right i))
  let xl := fun i (c : Q i) b => φ (σ b) i (left i c b)
  let xr := fun i (d : D i) b => φ (σ b) i (right i d b)
  have fl : SameFibres (K := fun i => ∀ b, F (σ b) i) g w left xl :=
    fun l i c d => both l i (.inl c) (.inl d)
  have fr : SameFibres (K := fun i => ∀ b, F (σ b) i) g w right xr :=
    fun l i c d => both l i (.inr c) (.inr d)
  have bd := fun l => (ha l).2
  rw [sheet_price (rootSector t) a bd q Δ j fl,sheet_price (rootSector t) a bd q Ξ k fr]
  exact common_sheet hc φ hp hh (sheet T (rootSector t) w a bd q)

end
end Erdos366.DualGate
