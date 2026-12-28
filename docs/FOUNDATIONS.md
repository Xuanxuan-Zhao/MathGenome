# Foundations

The five books cover mathematical structures, ordered structures, axiomatic set theory, model theory and category theory. Each entry links the statement, its argument and the corresponding Lean declarations. The source maps provide titles and statements in English and Chinese.

| Volume | Pages | Original entries | Supporting entries | Lean declarations | Definition values | Files |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| [FND-01 · Mathematical Structures and Number Systems](notes/FND-01/FND-01.pdf) | 62 | 41 | 32 | 300 | 32 | [LaTeX](notes/FND-01/FND-01-latex.zip) · [Map](notes/FND-01/reviewed-source-map.json) |
| [FND-07 · Order, Lattices, and Boolean Structures](notes/FND-07/FND-07.pdf) | 74 | 44 | 56 | 394 | 88 | [LaTeX](notes/FND-07/FND-07-latex.zip) · [Map](notes/FND-07/reviewed-source-map.json) |
| [FND-02 · Axiomatic Set Theory](notes/FND-02/FND-02.pdf) | 135 | 47 | 148 | 700 | 283 | [LaTeX](notes/FND-02/FND-02-latex.zip) · [Map](notes/FND-02/reviewed-source-map.json) |
| [FND-03 · Model Theory](notes/FND-03/FND-03.pdf) | 194 | 52 | 212 | 853 | 174 | [LaTeX](notes/FND-03/FND-03-latex.zip) · [Map](notes/FND-03/reviewed-source-map.json) |
| [FND-08 · Category Theory](notes/FND-08/FND-08.pdf) | 145 | 62 | 123 | 792 | 267 | [LaTeX](notes/FND-08/FND-08-latex.zip) · [Map](notes/FND-08/reviewed-source-map.json) |

## Using the formal results

To use all five books, add `import MathGenome.FoundationsStructuresOrderSetsModelsCategories`. To use one book and its dependencies, choose one of the examples below.

### FND-01 · The unique comparison of complete ordered fields

[FND01-D02-05](notes/FND-01/FND-01.pdf#page=37)

```lean
import MathGenome.FoundationsStructuresOrderSetsModelsCategories.Topics.JointFoundations.FND01

#check JointFoundations.FND01.D02_05.cauchyDedekind
```

### FND-07 · Hölder's embedding theorem

[FND07-C05-05](notes/FND-07/FND-07.pdf#page=27)

```lean
import MathGenome.FoundationsStructuresOrderSetsModelsCategories.Topics.JointFoundations.FND07

#check JointFoundations.FND07.C05_05.holder
```

### FND-02 · Finite fragments and the independence of CH

[FND02-C06-07](notes/FND-02/FND-02.pdf#page=45)

```lean
import MathGenome.FoundationsStructuresOrderSetsModelsCategories.Topics.JointFoundations.FND02

#check JointFoundations.FND02.C06_07.equivalence
```

### FND-03 · Equal-characteristic tame AKE and a mixed-characteristic obstruction

[FND03-D06-04](notes/FND-03/FND-03.pdf#page=110)

```lean
import MathGenome.FoundationsStructuresOrderSetsModelsCategories.Topics.JointFoundations.FND03

#check JointFoundations.FND03.AKE.tameEquivalence
```

### FND-08 · The Yoneda lemma and representability

[FND08-C02-01](notes/FND-08/FND-08.pdf#page=12)

```lean
import MathGenome.FoundationsStructuresOrderSetsModelsCategories.Topics.JointFoundations.FND08

#check JointFoundations.FND08.covariantYoneda
```

## Following the references

In the [five-book archive](https://github.com/Xuanxuan-Zhao/MathGenome/releases/download/v0.55.0/MathGenome-Foundations-Notes-v0.55.0.zip), find an identifier in `index.tsv`. It gives statement, proof and declaration-index page numbers, counted from the first PDF page. Look up the same identifier in `bindings.tsv` for each implementation and specification. The `value` column identifies definitions with a separate value specification.

The 81 additional locations in `supplementary.tsv` help trace supporting arguments. Eleven of them point to file-local declarations. The generated equation `JointFoundations.FND03.bethFrom.eq_1` points to the recursive definition in the specification file. For reusable names, use the `actual` column in `bindings.tsv`.

To rebuild a book, extract its LaTeX ZIP into a separate folder and run `pdflatex main.tex` three times there. Keep the five published PDFs in one folder under their supplied names to follow links between books.
