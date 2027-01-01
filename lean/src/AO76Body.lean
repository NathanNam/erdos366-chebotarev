import AO76Seed

namespace Erdos366.Splice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open scoped Classical

variable {L : PriceModel} {X V : Type} [Fintype X] [Nonempty X] [Fintype V] [AddCommGroup V]
  {A : Env X} {I J K : Sector} {b : Body L X} {x : X → V} {d : ℝ}

def arena (A : Env X) (J K : Sector) (V : Type) [Fintype V] [Nonempty V] :=
  A.prod (world J K V)

def port (x : X → V) (w : X × (V × V)) := x w.1

def diff (x : X → V) (w : X × (V × V)) := x w.1 - total w.2

def base (b : Body L X) (V : Type) [Fintype V] : Body L (X × (V × V)) :=
  b.comap Prod.fst + (pair L V 0 0).comap Prod.snd

def attach (b : Body L X) (x : X → V) (d : ℝ) :=
  base b V + tap L (up d) (diff x)

omit [Fintype X] [Nonempty X] in
theorem port_type (hx : A.Typed I x) : (arena A J K V).Typed I (port x) :=
  fun _ _ hab => hx hab.1

omit [Fintype X] [Nonempty X] in
theorem diff_type (h : I.Bisect J K) (hx : A.Typed I x) :
    (arena A J K V).Typed I (diff x) :=
  fun _ _ hab => congrArg₂ (· - ·) (hx hab.1) (total_type h hab.2)

omit [Nonempty X] [AddCommGroup V] in
theorem base_sep (hb : b.Sep) : (base b V).Sep := hb.prod (pair_sep L V 0 0)

omit [Nonempty X] in
theorem attach_sep (hb : b.Sep) : (attach b x d).Sep := (base_sep hb).add_right _

theorem base_cost (hb : b.Sep) :
    (base b V).cost (arena A J K V) = b.cost A := by
  unfold base arena
  rw [cost_prod _ _ hb (pair_sep ..),pair_cost]
  simp

omit [Nonempty X] [AddCommGroup V] in
theorem port_held {p : Plane} (hx : Holds b (tap L p x)) :
    Holds (base b V) (tap L p (port x)) := by
  have h := hx.comap (Prod.fst : X × (V × V) → X)
  rw [comap_tap] at h
  exact h.right _

omit [Nonempty X] in
theorem parts (b : Body L X) (V : Type) [Fintype V] :
    Holds (base b V) (tap L 0 (fun w => w.2.1)) ∧
    Holds (base b V) (tap L 0 (fun w => w.2.2)) := by
  unfold base pair
  rw [comap_add,comap_tap,comap_tap]
  exact ⟨(holds_tap.right _).left _, (holds_tap.left _).left _⟩

omit [Nonempty X] in
theorem diff_held (hx : Holds b (tap L 0 x)) :
    Holds (base b V) (tap L 0 (diff x)) := by
  obtain ⟨hy,hz⟩ := parts b V
  have ht : Holds (base b V) (tap L 0 (fun w => total w.2)) :=
    compute hy hz (fun _ _ a c => congrArg₂ (· + ·) a c)
  exact compute (port_held hx) ht (fun _ _ a c => congrArg₂ (· - ·) a c)

end
end Erdos366.Splice
