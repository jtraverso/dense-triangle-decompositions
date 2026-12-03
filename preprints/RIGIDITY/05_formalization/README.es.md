# Suplemento en Lean del artículo C · Preprint 1.0

La [entrada de Lean](lean/PaperC.lean) y la [auditoría de axiomas](lean/PaperCAxiomAudit.lean) pertenecen al árbol de 357 fuentes cubierto por la compilación que terminó el 3 de diciembre de 2026. La [tabla de correspondencia](FORMAL_CORRESPONDENCE.es.md) vincula los resultados del artículo con sus declaraciones. El [registro de fuentes](evidence/source-receipt.json) contiene las huellas, las revisiones fijadas y las importaciones externas directas.

## Reproducción con dependencias precompiladas

Lake completó la compilación de Paper C al séptimo intento. El registro conserva los seis intentos fallidos y la ejecución final, que reutilizó artefactos de los intentos anteriores. El estado de salida y los 16 informes de axiomas de la auditoría agregada corresponden a esa última ejecución. Para reproducirla se necesitan Lean `4.35.0-rc3` y las bibliotecas precompiladas que corresponden a las revisiones y archivos del registro de fuentes.

- Para `dense-triangle-papers`, use el [suplemento común de A y B](https://github.com/jtraverso/dense-triangle-decompositions/tree/v1.0/preprints/INTEGRAL/05_formalization).
- Para `steiner-bicolorings`, use el [archivo Lean v1.0 de CDR III](https://github.com/jtraverso/cdr-steiner-preprints/releases/download/paper-iii-v1.0/CDRIII_Lean_v1.0.zip). Desde el directorio de extracción, `sha256sum -c /ruta/a/CDRIII-source-SHA256SUMS` comprueba las 1307 fuentes Lean contra el [manifiesto](evidence/CDRIII-source-SHA256SUMS).
- El cierre de siete módulos de `RefinedAbsorption.Kirkman` coincide con el suplemento común de A y B. El registro de fuentes identifica la revisión original y las huellas de los siete módulos.
- Para `physical-typed-absorption` y Mathlib, use las revisiones fijadas en el registro.

Prepare un archivo JSON que asocie cada nombre de `dependency_artifact_roots` con la ruta absoluta a su biblioteca Lean precompilada. En un proyecto Lake suele ser `.lake/build/lib/lean`. Cada directorio debe contener las rutas de módulos desde su espacio de nombres superior. Guarde este archivo local fuera de la distribución.

Desde `05_formalization/`, ejecute `python configure_dependencies.py /ruta/a/artifacts.json`. El programa comprueba que cada importación externa directa esté disponible en el directorio asignado. Luego ejecute

```sh
cd lean
lake --no-cache build +PaperCAxiomAudit:olean
```

El [registro de compilación](evidence/rebuild.log) corresponde a la versión auditada. Para comprobar por separado la aritmética de orden del Corolario 2.3, ejecute `lean CompleteOrderArithmetic.lean` desde `lean/`. El [informe de axiomas](evidence/complete-order-arithmetic.log) registra esa comprobación.
