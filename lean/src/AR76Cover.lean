import AR76Leaves

namespace Erdos366.QuotientTerm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {X Y Z ι β δ : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype Z] [Nonempty Z] [Fintype ι] [DecidableEq ι]
    {A : Env X} {B : Env Y} {C : Env Z} {I J : Sector} {H S s a : ℝ}
variable {t l k : Tree β δ} {m : δ} {F : δ → Law ι}
    {x : β → X → Vec ι} {a₀ : β → ℝ} {p : Path A B} {q : Path B C}
    {v : Y → Vec ι} {w : Z → Vec ι}
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]

def Covers (W : World T) (I : Sector) (f : δ → ∀ i, G i →+ G i →+ G i)
    (x : β → W.Val G) (h : ℝ) (t : Tree β δ) (y : W.Val G) :=
  (∀ z, Realizes W I f x t z → ∀ r : ℝ, 0 ≤ r → r * 3^depth t ≤ 3*h →
      W.At (up r) (y-z)) ∧
  ((∃ d : α → ℝ, Tendsto d (u : Filter α) atTop) → ∃ z, Realizes W I f x t z) ∧
  ∀ z z', Realizes W I f x t z → Realizes W I f x t z' →
    ∀ r : ℝ, W.At (up r) (z-z')

omit [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι] in
theorem observed_covers (ht : Ordered I t) (hx : Inputs A x a₀ t)
    (ho : Observed I H F x t p v) (hs : 0 ≤ s)
    {z : W.Val (fun _ => Y)} (hz : W.Sees (p.read T s) z)
    (φ : ∀ i, Vec ι →+ G i) (f : δ → ∀ i, G i →+ G i →+ G i) (hf : Compatible F φ f) :
    Covers W I f (fun n => image W (backVal W p z) φ (x n)) (s*H) t (image W z φ v) := by
  have ha := leaves_available hx hz φ
  refine ⟨fun _ hz' _ => shadow ht ha (ho hs hz φ f hf) hz',?_,
    fun _ _ hy hy' => independent ht ha hy hy'⟩
  rintro ⟨d,hd⟩
  obtain ⟨y,hy,_⟩ := realize hd ht ha f
  exact ⟨y,hy⟩

theorem source_height {x : β → W.Val G} {f : δ → ∀ i, G i →+ G i →+ G i}
    {y z : W.Val G} {b : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hc : Covers W I f x (s*(3^depth t * b)) t y)
    (hz : Realizes W I f x t z) : W.At (up (s*b)) (y-z) := by
  apply hc.1 z hz _ (mul_nonneg hs hb)
  have hp : 0 ≤ s*b * 3^depth t := by positivity
  linarith only [hp]

end
end Erdos366.QuotientTerm
