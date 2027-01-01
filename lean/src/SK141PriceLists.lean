import OAI.NumberTheory.Beal.ProbeCalculus.ProbeMasks
import OAI.NumberTheory.Beal.ProbeCalculus.ReadInterpolation
import OAI.NumberTheory.Beal.Cone

/-! Prices 6.19 and 6.23, after a fixed ordinary realization.
Every port has its own seed, and all seeds are subtracted exactly once. -/
namespace Erdos366.Register.Supply
noncomputable section
open scoped Classical
open Filter OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus (Series)
open OAI.NumberTheory.Beal.ProbeCalculus.Internal
attribute [local instance] Cone.costs
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {n : ℕ}

/-- Prices 3851–3852. A countably infinite source index and a free ultrafilter. -/
def sourceLimit (u : Ultrafilter ι) : Prop :=
  Nonempty (ι ≃ ℕ) ∧ u.toFilter ≤ Filter.cofinite

/-- The list length is fixed before the ultralimit. Groups, environments,
and bodies may vary with the index. -/
structure Batch (L : Series u) (n : ℕ) where
  X : Fin n → ι → Type
  [fin : ∀ j i, Finite (X j i)]
  [grp : ∀ j i, AddCommGroup (X j i)]
  I : Fin n → Sector
  P : ∀ j, Raw L (X j)
  bounded : ∀ j, ∃ a b : ℝ,
    Probe.tap (up a) ≤ Probe.mk (I j) (P j) ∧ Probe.mk (I j) (P j) ≤ Probe.tap (up b)

attribute [instance] Batch.fin Batch.grp

abbrev Args (B : Batch L n) (C : ι → Type) := ∀ j i, C i → B.X j i

variable {C D : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
  [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]

def ok (Γ : Ctx L C) (B : Batch L n) (x : Args B C) : Prop :=
  ∀ j, Γ.Typed (B.I j) (x j) ∧ ∃ a : ℝ, Γ.At (fun _ => up a) (x j)

def supplied (Γ : Ctx L C) (B : Batch L n) (x : Args B C) (s : Fin n → Plane) : Prop :=
  ∀ j, Γ.Supplies ((B.P j).shift (fun _ => s j)) (x j)

abbrev PortSeeds (B : Batch L n) (i : ι) := ∀ j, (B.P j).Y i

def expanded (Γ : Ctx L C) (B : Batch L n) (x : Args B C) (s : Fin n → Plane) (i : ι) :
    Body (L.lab i) (C i × PortSeeds B i) :=
  (Γ.b i).comap Prod.fst + ∑ j,
    (((B.P j).b i).shift (s j)).comap (fun p => (x j i p.1, p.2 j))

def value (Γ : Ctx L C) (B : Batch L n) (x : Args B C) (s : Fin n → Plane) : Asymptotic u :=
  Asymptotic.mk u (fun i => (expanded Γ B x s i).cost
    ((Γ.A i).prod (Env.pi (fun j => (B.P j).B i)))) -
      ∑ j, ((B.P j).shift (fun _ => s j)).seed.price

def charge (Γ : Ctx L C) (B : Batch L n) (x : Args B C) : Asymptotic u :=
  value Γ B x 0 - Γ.price

/-- Move groups of fixed entries only by translations. The more general
Body.Slide relation would also allow varying diagonal weights. -/
def motion {M : PriceModel} {Y : Type} (t : ℝ) (b₀ b₁ bₜ : Body M Y) : Prop :=
  ∃ (m : ℕ) (F : Fin m → Body M Y) (a b : Fin m → Plane),
    b₀ = ∑ k, (F k).shift (a k) ∧ b₁ = ∑ k, (F k).shift (b k) ∧
    bₜ = ∑ k, (F k).shift ((1-t) • a k + t • b k)

/-- Prices 4726–4742. Triangular change on the ordinary context,
common translation, and simultaneous motion of base legs and probe shifts. -/
def p6_23 : Prop :=
  ∀ (ι : Type) (u : Ultrafilter ι), sourceLimit u → ∀ (L : Series u) (n : ℕ) (B : Batch L n)
    (C : ι → Type) [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
    (Γ : Ctx L C) (x : Args B C), ok Γ B x →
    (∀ (D : ι → Type) [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
       (Δ : Ctx L D) (e : ∀ i, D i ≃ C i), Γ.Iso Δ e →
       let y : Args B D := fun j i d => x j i (e i d)
       value Δ B y 0 = value Γ B x 0 ∧ charge Δ B y = charge Γ B x ∧
       (supplied Δ B y 0 ↔ supplied Γ B x 0)) ∧
    (∀ a : Plane,
       let Δ := Γ.shift (fun _ => a)
       let s : Fin n → Plane := fun _ => a
       value Δ B x s = value Γ B x 0 + Asymptotic.mk u (fun i => (Γ.A i).drift a) ∧
       value Δ B x s - Δ.price = charge Γ B x ∧
       (supplied Δ B x s ↔ supplied Γ B x 0)) ∧
    (∀ (Δ Θ : Ctx L C) (t : ℝ) (a b : Fin n → Plane), t ∈ Set.Icc (0:ℝ) 1 →
       Γ.A = Θ.A → Δ.A = Θ.A → (∀ᶠ i in u, motion t (Γ.b i) (Δ.b i) (Θ.b i)) →
       ok Δ B x → ok Θ B x →
       value Θ B x ((1-t) • a + t • b) ≤ (1-t) • value Γ B x a + t • value Δ B x b)

end
end Erdos366.Register.Supply
