import BT78Finish
import OAI.NumberTheory.Beal.Mean.Basic

namespace Erdos366.ShadowGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.LeafScale
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

/-- The raw charges come from an actual estimated cut in a context.
The external dilation z in Spectral acts on sites by its reciprocal.
Neither a scalar bound nor negligibility is a field of this predicate. -/
def Observation {β : Type} (t : Tree β Unit) (e G : ℕ) (z n c : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι), Fintype.card ι = batch G * e ∧
    ∃ (X Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (U : Env X) (V : Env Y)
      (p : Path U V) (x : β → X → Vec ι) (v : Y → Vec ι)
      (α : Type) (u : Ultrafilter α) (T : Series u) (P : α → Type)
      (_ : ∀ i, Fintype (P i)) (_ : ∀ i, Nonempty (P i))
      (Γ : Ctx T P) (f : ∀ i, P i → X)
      (k : ∀ i, Copy (Γ.A i) Y) (Δ : Ctx T (fun i => (k i).V)) (l : List (Request T P)),
      Estimate p Γ k x t v (fun _ => 1/z) (cap t G) (slack G) f Δ ∧
      n = Asymptotic.st (netCost p Γ (fun _ => 1/z) Δ) ∧
      c = Asymptotic.st (change Γ k Δ l)

variable {β : Type} {t : Tree β Unit} {D e G : ℕ} {A : ℝ}

/-- For any old sequential list, the same copy realizes observations at
all positive dilations. The additional context is chosen before the list. -/
theorem observe {X Y ι : Type} [Fintype Y] [Nonempty Y] [Fintype ι] [DecidableEq ι]
    {U : Env X} {V : Env Y} {p : Path U V} {x : β → X → Vec ι} {v : Y → Vec ι}
    {α : Type} {u : Ultrafilter α} {T : Series u} {P : α → Type}
    [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    {Γ : Ctx T P} {f : ∀ i, P i → X} {I : Sector} {F : Unit → Law ι} {r : Design}
    (hk : Fintype.card ι = batch G * e) (o : UniformOver p I F r x t v Γ f D e G) :
    ∃ k : ∀ i, Copy (Γ.A i) Y, ∀ z : ℝ, 0 < z →
      ∃ Δ : Ctx T (fun i => (k i).V),
        Estimate p Γ k x t v (fun _ => 1/z) (cap t G) (slack G) f Δ ∧
        ∀ l : List (Request T P), Observation t e G z
          (Asymptotic.st (netCost p Γ (fun _ => 1/z) Δ)) (Asymptotic.st (change Γ k Δ l)) := by
  obtain ⟨k,_,go⟩ := o
  refine ⟨k,fun z hz => ?_⟩
  obtain ⟨Δ,h,_⟩ := go (fun _ => 1/z) (Eventually.of_forall fun _ => by positivity)
  exact ⟨Δ,h,fun l =>
    ⟨ι,inferInstance,inferInstance,hk,X,Y,inferInstance,inferInstance,U,V,p,x,v,α,u,T,P,inferInstance,inferInstance,Γ,f,k,Δ,l,h,rfl,rfl⟩⟩

def margin (G : ℕ) (A : ℝ) (J : Sector) := (batch G:ℝ) * J.mass * (G:ℝ)^(-A)

/-- Convert back to the reported units by multiplying the ordinary
costs by z. Correct also for extensions and lists varying with z. -/
theorem units (he : 0 < e) (h : Ready D e G A) (hd : depth t ≤ D)
    (hj : Erdos366.RawPacket.Centered (radius G) (rootSector t))
    {z n c : ℝ} (hz : 0 < z) (o : Observation t e G z n c) :
    (0 ≤ z*n ∧ z*n ≤ margin G A (rootSector t)) ∧ |z*c| ≤ margin G A (rootSector t) := by
  obtain ⟨ι,_,_,hk,X,Y,_,_,U,V,p,x,v,α,u,T,P,_,_,Γ,f,k,Δ,l,hc,rfl,rfl⟩ := o
  have hz' : 0 < 1/z := by positivity
  have h0 := charge he h hd hj hk (Eventually.of_forall fun _ => hz'.le) hc
  obtain ⟨hn,hl⟩ := reported hz' h0
  have eq (a : ℝ) : a / (1/z) = z*a := by rw [div_div_eq_mul_div,div_one,mul_comm]
  rw [eq] at hn
  exact ⟨hn,by rw [← eq];exact hl l⟩

theorem preserve {Z : Type*} (m : Mean Z) {f g : Z → ℝ} {b : ℝ}
    (h : ∀ i, (0 ≤ f i ∧ f i ≤ b) ∧ |g i| ≤ b) :
    (0 ≤ m f ∧ m f ≤ b) ∧ |m g| ≤ b := by
  have f0 := fun i => (h i).1.1
  have fb := fun i => (h i).1.2
  have bdd := Mean.Bdd.of_interval f0 fb
  exact ⟨⟨m.nonneg bdd f0,m.le_const bdd fb⟩,m.abs_le fun i => (h i).2⟩

/-- First average the reported values over systems for each dilation,
then over the dilations. No invariant-mean or boundedness assumption
on the prices before subtraction is needed for this estimate. -/
theorem iterated (he : 0 < e) (h : Ready D e G A) (hd : depth t ≤ D)
    (hj : Erdos366.RawPacket.Centered (radius G) (rootSector t))
    {J : Type*} {K : J → Type*} (outer : Mean J) (inner : ∀ j, Mean (K j))
    (z : J → ℝ) (hz : ∀ j, 0 < z j)
    (n c : ∀ j, K j → ℝ)
    (o : ∀ j i, Observation t e G (z j) (n j i) (c j i)) :
    let fee := outer (fun j => inner j (fun i => z j * n j i))
    let delta := outer (fun j => inner j (fun i => z j * c j i))
    (0 ≤ fee ∧ fee ≤ margin G A (rootSector t)) ∧
      |delta| ≤ margin G A (rootSector t) := by
  intro fee delta
  exact preserve outer (fun j => preserve (inner j) (fun i => units he h hd hj (hz j) (o j i)))

end
end Erdos366.ShadowGate
