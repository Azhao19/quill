-- A different predicate name, implicit arguments and a nested proof term.
def LeftCancel {X Y : Type} (u : X → Y) : Prop :=
  ∀ {s t}, u s = u t → s = t

theorem chain {A B C D : Type} (u : A → B) (v : B → C) (w : C → D)
    (left : LeftCancel u) (mid : LeftCancel v) (right : LeftCancel w) :
    LeftCancel (w ∘ v ∘ u) := by
  intro a b same
  exact left (mid (right same))

-- A different logical connective, with a shared intermediate result.
theorem twice (p q : Prop) (hp : p) (hq : q) : (p ∧ q) ∧ (p ∧ q) :=
  have both := And.intro hp hq
  And.intro both both

-- Exercise for the rule language. See examples/symmetry.rule.
theorem backwards {A : Type} (x y : A) (h : x = y) : y = x :=
  Eq.symm h

theorem specialize {A B : Type} (u : A → B) (cancel : LeftCancel u)
    (x y : A) (h : u x = u y) : x = y :=
  cancel h

-- Surjectivity and one-sided inverses, without Mathlib or choice.
def Surjective {A B : Type} (f : A → B) : Prop :=
  ∀ y, ∃ x, f x = y

def LeftInverse {A B : Type} (g : B → A) (f : A → B) : Prop :=
  ∀ x, g (f x) = x

def RightInverse {A B : Type} (g : B → A) (f : A → B) : Prop :=
  ∀ y, f (g y) = y

theorem surj_comp {A B C : Type} (f : A → B) (g : B → C)
    (hf : Surjective f) (hg : Surjective g) : Surjective (g ∘ f) := by
  intro z
  obtain ⟨y, hy⟩ := hg z
  obtain ⟨x, hx⟩ := hf y
  exact ⟨x, (congrArg g hx).trans hy⟩

theorem surj_of_comp {A B C : Type} (f : A → B) (g : B → C)
    (h : Surjective (g ∘ f)) : Surjective g := by
  intro z
  obtain ⟨x, hx⟩ := h z
  exact ⟨f x, hx⟩

theorem surj_of_right_inverse {A B : Type} (f : A → B) (g : B → A)
    (h : RightInverse g f) : Surjective f := by
  intro y
  exact ⟨g y, h y⟩

theorem inj_of_left_inverse {A B : Type} (f : A → B) (g : B → A)
    (h : LeftInverse g f) : LeftCancel f := by
  intro x y hxy
  calc
    x = g (f x) := (h x).symm
    _ = g (f y) := congrArg g hxy
    _ = y := h y

-- Surjectivity makes a left inverse a two-sided inverse.
theorem right_inverse_of_surjective {A B : Type} (f : A → B) (g : B → A)
    (hf : Surjective f) (h : LeftInverse g f) : RightInverse g f := by
  intro y
  obtain ⟨x, hx⟩ := hf y
  calc
    f (g y) = f (g (f x)) := congrArg f (congrArg g hx.symm)
    _ = f x := congrArg f (h x)
    _ = y := hx

-- Pointwise uniqueness avoids a dependency on function extensionality.
theorem inverse_unique {A B : Type} (f : A → B) (g h : B → A)
    (hl : LeftInverse g f) (hr : RightInverse h f) (y : B) : g y = h y := by
  calc
    g y = g (f (h y)) := congrArg g (hr y).symm
    _ = h y := hl (h y)

theorem left_inverse_comp {A B C : Type} (f : A → B) (g : B → C)
    (u : B → A) (v : C → B) (hu : LeftInverse u f) (hv : LeftInverse v g) :
    LeftInverse (u ∘ v) (g ∘ f) := by
  intro x
  exact (congrArg u (hv (f x))).trans (hu x)
