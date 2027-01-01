import AC21Tuple
import AC21Primary

namespace Erdos366.Prefix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Filter OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone
variable {ι : Type} {u : Ultrafilter ι} {S : Series u} {I : Sector}
  {X Y D : Type} [Finite X] [AddCommGroup X] [Finite Y] [AddCommGroup Y]
  [Finite D] [AddCommGroup D]
  (b t : Plane) (f : D →+ X) (r : X →+ Y)
local notation "Obs" => Probe S I
local notation "PX" => Probe S I (fun _ => X)
local notation "PD" => Probe S I (fun _ => D)
local notation "PY" => Probe S I (fun _ => Y)

open NumberField
variable {E : Type} [Field E] [NumberField E] {P d n : ℕ} [NeZero P] [NeZero n] [NeZero d]
  {α : Type} [Fintype α] {δ : Type}

/-- Linear form on a reduction of the tuple. Its coefficients are representatives
in the ring of integers and can be chosen separately at each finite precision. -/
def row (hd : d ∣ n) (a : α → 𝓞 E) : (α → ModO E n) →+ ModO E d where
  toFun x := ∑ j, modO d (a j) * red E hd (x j)
  map_zero' := by simp
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]

omit [NumberField E] [NeZero P] [NeZero n] [NeZero d] in
theorem row_square (P₀ c : ℕ) (hp : P = P₀*c) (hd : d ∣ n) (hd' : P₀*d ∣ P*n)
    (a : α → 𝓞 E) (x : α → ModO E n) :
    row hd' a (coord α (embed E P n) x) = primary_embed E P₀ c d (row hd a x) := by
  change (∑ j, modO (P₀*d) (a j) * red E hd' (embed E P n (x j))) =
    primary_embed E P₀ c d (∑ j, modO d (a j) * red E hd (x j))
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [red_primary E P P₀ c hp hd,primary_mul]

def forms (S : Series u) (I : Sector) (b : Plane) (hd : d ∣ n)
    (a : δ → α → 𝓞 E) (w : δ → Plane) (l : List δ) :
    Probe S I (fun _ => α → ModO E n) :=
  l.foldr (fun j R => R ⊔ known S I b (w j) (row hd (a j))) (Probe.tap b)

theorem tuple_forms (P₀ c : ℕ) [NeZero P₀] (hp : P = P₀*c) (hu : Nat.Coprime c d)
    (hd : d ∣ n) (hd' : P₀*d ∣ P*n) (a : δ → α → 𝓞 E) (w : δ → Plane) (l : List δ)
    (hb : ∀ j ∈ l, ∀ z ∈ I, temp z b ≤ temp z (w j)) :
    (forms S I b hd' a w l).pull b (fun _ => coord α (embed E P n)) =
      forms S I b hd a w l := by
  unfold forms
  induction l with
  | nil => rw [List.foldr_nil,List.foldr_nil,Probe.pull_tap]
  | cons j l ih =>
    rw [List.foldr_cons,List.foldr_cons,Probe.pull_sup,ih (fun k hk => hb k (List.mem_cons_of_mem _ hk)),
      tap_square b (w j) _ _ _ (primary_embed E P₀ c d) (hb j List.mem_cons_self)
        (primary_inj E P₀ c d hu) (row_square P₀ c hp hd hd' (a j))]

theorem forms_below (hd : d ∣ n) (a : δ → α → 𝓞 E) (w : δ → Plane) (l : List δ)
    (hb : ∀ z ∈ I, temp z b ≤ temp z t) (hw : ∀ j ∈ l, ∀ z ∈ I, temp z (w j) ≤ temp z t) :
    forms S I b hd a w l ≤ Probe.tap t := by
  unfold forms
  induction l with
  | nil => exact Probe.tap_mono hb
  | cons j l ih =>
    rw [List.foldr_cons]
    refine sup_le (ih fun k hk => hw k (List.mem_cons_of_mem _ hk)) ?_
    exact Probe.le_iff.mpr fun _ _ hx => World.has_pull.mpr
      ⟨hx.mono (Probe.tap_mono hb),(hx.mono (Probe.tap_mono (hw j List.mem_cons_self))).post_tap
        (fun _ => row hd (a j))⟩

end
end Erdos366.Prefix
