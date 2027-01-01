import AU76Probe
import AT76Exact

namespace Erdos366.ReadingGate
/- Joint evaluation and price comparison.
The readings in each list may have different target groups.
The change of price is bounded once per list. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange Erdos366.TapPrice
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}

/-- Change the assignment, keeping the probe and target group. -/
def along (j : ∀ i, Q i → P i) (a : Request T P) : Request T Q :=
  ⟨a.R, a.probe, fun i => a.port i ∘ j i⟩

omit [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] in
theorem read_along (a : List (Request T P)) (j : ∀ i, Q i → P i) (Ξ : Ctx T D)
    (l : ∀ i, D i → Q i) :
    sequential (a.map (along j)) Ξ l = sequential a Ξ (fun i => j i ∘ l i) := by
  induction a generalizing D with
  | nil => rfl
  | cons b a ih =>
    rw [List.map_cons,sequential,sequential]
    exact congrArg (_ + ·) (ih (Ξ.att b.probe (fun i => b.port i ∘ j i ∘ l i))
      (fun i => l i ∘ Prod.fst))

/-- One reading, specified before the evaluation variables. A witness is
an ordinary request on an extension. It persists and any two witnesses
on the same assignment have identical increments in all further extensions.
Existence uses only attachments already supplied at the time of each step. -/
structure Reading (Γ : Ctx T P) where
  holds : ∀ {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)],
    Ctx T Q → (∀ i, Q i → P i) → Request T Q → Prop
  extend : ∀ {Q D : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)] {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i} {a : Request T Q},
    holds Δ j a → Δ.Ext Ξ l → holds Ξ (fun i => j i ∘ l i) (along l a)
  same : ∀ {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Δ : Ctx T Q} {j : ∀ i, Q i → P i} {a b : Request T Q},
    Γ.Ext Δ j → holds Δ j a → holds Δ j b → EqualPrice Δ a b
  realize : ∀ {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Δ : Ctx T Q} {j : ∀ i, Q i → P i}, Γ.Ext Δ j →
    ∃ (D : α → Type) (_ : ∀ i, Finite (D i)) (_ : ∀ i, Nonempty (D i))
      (Ξ : Ctx T D) (l : ∀ i, D i → Q i) (b : Asymptotic u) (a : Request T D),
      FreePath Δ Ξ l b ∧ holds Ξ (fun i => j i ∘ l i) a

/-- An unrestricted reading on the old assignment. -/
def ordinary (Γ : Ctx T P) (a : Request T P) : Reading Γ where
  holds _ j b := b = along j a
  extend := by intros; subst_vars; rfl
  same := by
    intro Q _ _ Δ j b c e hb hc
    subst b c
    unfold EqualPrice
    intros
    rfl
  realize := by
    intro Q _ _ Δ j _
    exact ⟨Q,_,_,Δ,fun _ => id,0,along j a,.start,rfl⟩

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange Erdos366.TapPrice
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}

/-- Joint evaluation on a single assignment. Each component may read a
different expression in a different group, with a separate ceiling. -/
def Joint (rows : List (Reading Γ)) (Δ : Ctx T Q)
    (j : ∀ i, Q i → P i) (req : List (Request T Q)) : Prop :=
  List.Forall₂ (fun r a => r.holds Δ j a) rows req

variable {rows : List (Reading Γ)} {req alt : List (Request T Q)}

theorem move_joint (w : Joint rows Δ j req) (e : Δ.Ext Ξ l) :
    Joint rows Ξ (fun i => j i ∘ l i) (req.map (along l)) := by
  unfold Joint at *
  induction w with
  | nil => exact .nil
  | @cons r a rs as' h _ ih => exact .cons (r.extend h e) ih

theorem agree_joint (e : Γ.Ext Δ j) (w : Joint rows Δ j req) (v : Joint rows Δ j alt) :
    sequential req Δ (fun _ => id) = sequential alt Δ (fun _ => id) := by
  apply joint_price _ Δ.ext_refl
  unfold Joint at w v
  induction w generalizing alt with
  | nil => cases v; exact .nil
  | @cons r a rs as' h _ ih =>
    cases v with
    | cons g g' => exact .cons (r.same e h g) (ih g')

/-- An evaluation starts in an arbitrary original extension. It only adds
supplied attachments. Every read is made on the resulting common assignment. -/
def Bill (rows : List (Reading Γ)) (Δ : Ctx T Q) (j : ∀ i, Q i → P i)
    (r : Asymptotic u) : Prop :=
  ∃ (D : α → Type) (_ : ∀ i, Finite (D i)) (_ : ∀ i, Nonempty (D i))
    (Ξ : Ctx T D) (l : ∀ i, D i → Q i) (b : Asymptotic u) (req : List (Request T D)),
    FreePath Δ Ξ l b ∧ Joint rows Ξ (fun i => j i ∘ l i) req ∧
    r = sequential req Ξ (fun _ => id)

theorem has_bill (e : Γ.Ext Δ j) (rows : List (Reading Γ)) :
    ∃ r, Bill rows Δ j r := by
  induction rows generalizing Q with
  | nil => exact ⟨_,Q,_,_,Δ,fun _ => id,0,[],.start,.nil,rfl⟩
  | cons r rs ih =>
    obtain ⟨D,_,_,Ξ,l,b,a,f,w⟩ := r.realize e
    obtain ⟨_,H,_,_,Λ,k,c,q,g,v,rfl⟩ := ih (e.trans (extends_free f))
    exact ⟨_,H,_,_,Λ,fun i => l i ∘ k i,b+c,along k a :: q,compose f g,
      List.Forall₂.cons (r.extend w (extends_free g)) v,rfl⟩

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange Erdos366.TapPrice
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}

variable {rows : List (Reading Γ)} {r s ε : Asymptotic u}

/-- Replay one joint evaluation over a new base. The seed bill is
unchanged, and the original error covers all of the final requests. -/
theorem carry_bill (a : Bill rows Δ j r) (e : Δ.Ext Ξ l) (m : Margin Δ Ξ l ε) :
    ∃ s, Bill rows Ξ (fun i => j i ∘ l i) s ∧ |s - r| ≤ ε := by
  obtain ⟨R,_,_,Ω,k,b,q,p,w,rfl⟩ := a
  obtain ⟨H,_,_,Λ,v,g,run,ex,comm,mm⟩ := repeat_path p e m
  have bound := list_bound mm q
  have moved := move_joint w ex
  have eq : (fun i => (j i ∘ k i) ∘ g i) = (fun i => (j i ∘ l i) ∘ v i) := by
    funext i x
    exact congrArg (j i) (congrFun (comm i) x)
  rw [eq] at moved
  refine ⟨_,⟨H,_,_,Λ,v,b,q.map (along g),run,moved,rfl⟩,?_⟩
  rw [read_along]
  exact bound

/-- A realization already on the starting assignment can be compared
there with any other one obtained by a free evaluation. -/
theorem fixed_price (e : Γ.Ext Δ j) (a : Bill rows Δ j r)
    {q : List (Request T Q)} (w : Joint rows Δ j q) :
    r = sequential q Δ (fun _ => id) := by
  obtain ⟨R,_,_,Ω,k,b,v,p,z,rfl⟩ := a
  have ex := extends_free p
  have eq := agree_joint (e.trans ex) z (move_joint w ex)
  rw [eq,read_along]
  exact preserved_list p q

theorem one_bill (e : Γ.Ext Δ j) (a : Bill rows Δ j r) (b : Bill rows Δ j s) : r = s := by
  obtain ⟨R,_,_,Ω,k,c,v,p,z,rfl⟩ := b
  have ex := extends_free p
  obtain ⟨t,d,eq⟩ := carry_bill a ex (exact_chain p)
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp eq)).symm.trans (fixed_price (e.trans ex) d z)

theorem price_exists (e : Γ.Ext Δ j) (rows : List (Reading Γ)) : ∃! r, Bill rows Δ j r := by
  obtain ⟨r,h⟩ := has_bill e rows
  exact ⟨r,h,fun _ s => one_bill e s h⟩

/-- Both evaluations can be chosen independently. No factor equal to
the number of terms, probes or intermediate attachments appears. -/
theorem perturb (d : Γ.Ext Δ j) (e : Δ.Ext Ξ l) (m : Margin Δ Ξ l ε)
    (a : Bill rows Δ j r) (b : Bill rows Ξ (fun i => j i ∘ l i) s) :
    |s - r| ≤ ε := by
  obtain ⟨t,c,h⟩ := carry_bill a e m
  exact (one_bill (d.trans e) c b) ▸ h

end

end Erdos366.ReadingGate
