# Artículo E · Suplemento en Lean

[English](README.md) · [Estado de la verificación](STATUS.md) · [Correspondencia con el artículo](FORMAL_CORRESPONDENCE.es.md) · [Fuentes](lean/PaperE.lean)

Este es el quinto artículo de la [serie sobre descomposiciones en triángulos y enumeración combinatoria](https://github.com/jtraverso/dense-triangle-decompositions/blob/main/SERIES.md). Retoma el problema de conteo del artículo B. Las demostraciones conservan el nombre de trabajo `DLP.PaperD.Below`. Los cuatro alias iniciales de `PaperE.lean` permiten citar esos resultados bajo el nombre `PaperE`. El artículo D publicado estudia las demandas fraccionales y tiene su propio suplemento.

Véase [STATUS.md](STATUS.md) para consultar la compilación y la auditoría de axiomas.

[Índice de los doce resultados numerados y los dos ejemplos](FORMAL_CORRESPONDENCE.es.md) · [JSON](COVERAGE.json)

## Reproducción

Los [685 archivos de entrada](inputs.json) comprenden 682 fuentes de Lean, la versión del compilador, la configuración de Lake y su manifiesto. El proyecto usa Lean 4.35.0-rc3 y Mathlib en la revisión `c55e6e786f49471c72fbddbec5415808896aec1e`. El [registro de dependencias](dependencies.json) identifica también los ocho paquetes que acompañan a Mathlib. No hacen falta objetos de compilaciones anteriores del proyecto.

Con Elan instalado, se parte de una copia nueva del suplemento. En Windows conviene usar una ruta corta. Desde el directorio `lean` se ejecutan los siguientes comandos. El primero obtiene la caché pública de Mathlib y se puede omitir si ya se dispone de las versiones requeridas y su caché.

~~~text
lake exe cache get
lake --fail-fast build PaperE
lake --no-build build PaperE
lake env lean PaperE.lean
~~~

El último comando muestra los cuatro alias originales y solicita los informes de axiomas de 72 declaraciones distintas. Entre ellas figuran el [Teorema 1.1](lean/PaperE.lean#L235), que fija la constante de la cota superior antes de elegir el exponente, y los tres resultados del Corolario 5.4 sobre [sustitución](lean/PaperE.lean#L121), [costo](lean/PaperE.lean#L152) y [pertenencia al retículo](lean/PaperE.lean#L206). Desde `05_formalization` se puede repetir la comprobación de los archivos, los objetos compilados y los informes con Python 3.11 o posterior.

~~~text
python -B audit.py
~~~

La auditoría rechaza fuentes alteradas, declaraciones ausentes, pruebas admitidas y cualquier axioma fuera de `propext`, `Classical.choice` y `Quot.sound`.

## Procedencia de las pruebas

El [inventario de fuentes](sources.json) identifica el origen de cada módulo. La [lista de fuentes y licencias](README.md#sources-and-attribution) incluye la serie, los proyectos de absorción refinada y absorción tipada, las formalizaciones de DLP y Nash–Williams y el trabajo de Q. Liu sobre grafos tripartitos. La adaptación de este último se encuentra en [Incidence](lean/Tripartite/Incidence.lean) y [WeightedCheck](lean/WeightedCheck.lean).
