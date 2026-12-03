# Umbral exacto de codegrado para los sistemas de ternas de Steiner y estabilidad de la obstrucción de Lee

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com)  
[ORCID 0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

**Artículo C · Preprint 1.0 · 3 de diciembre de 2026**  
DOI: <https://doi.org/10.5281/zenodo.24788612>

## Resumen

Para todo orden suficientemente grande $n\equiv1,3\pmod 6$, el codegrado mínimo que garantiza un sistema de ternas de Steiner en un hipergrafo 3-uniforme es $\lfloor3n/4\rfloor-1$. Si un hipergrafo carece de tal sistema y tiene codegrado al menos $149n/200-2$, una construcción de Lee con cuatro colores contiene todas sus ternas. Acotamos el número de cambios de caras necesarios para llegar a una construcción extremal y mostramos que toda obstrucción maximal por inclusión en este intervalo es un soporte completo de Lee. En complejos con aristas y caras ausentes, una obstrucción módulo cuatro próxima a su frontera de densidad impone una estructura cuantitativa de bloques en el esqueleto de aristas ausentes. Con al menos cinco bloques por color, la divisibilidad basta en los modelos de igualdad. Para tres y cuatro bloques damos un certificado entero de dimensión acotada que es necesario y suficiente para alineaciones arbitrarias, incluso con intersecciones de tamaño sublineal.

MSC 2020: 05B07, 05B30, 05C35, 05C70. Palabras clave: sistemas de ternas de Steiner, codegrado, descomposición en triángulos, estabilidad, retículos de incidencia.

## 1. El problema del codegrado

Sean $G=(V,E)$ un grafo simple y $H$ una familia de sus triángulos. Una descomposición de $(G,H)$ es una partición de $E$ en miembros de $H$. Si $G=K_n$, la descomposición es un sistema de ternas de Steiner contenido en el hipergrafo 3-uniforme $H$. Los órdenes admisibles son $n\equiv1,3\pmod6$.

Este es el tercer artículo de la serie sobre descomposición en triángulos y enumeración combinatoria. En la región de densidad fraccional del artículo A [4, Teorema 1.1], para complejos suficientemente grandes y con holgura positiva fija, existe una descomposición exactamente cuando el vector de unos de las aristas pertenece al retículo generado por los triángulos permitidos. Este retículo tiene índice a lo sumo dos en el de divisibilidad ordinaria. El artículo B [5, Teorema 1.1] cuenta las descomposiciones de los complejos compatibles de esa región. El logaritmo del recuento es $S^*-2|E|/3+O(n^{2-s})$ para cada $0<s<1/24$ fijo, donde $S^*$ es la entropía máxima de una descomposición fraccional. Aquí usamos el carácter del artículo A para identificar la obstrucción en el esqueleto completo y describir su estructura cuando faltan aristas.

Escribimos $n=|V|$. Sea $D$ una cota de $|V\setminus N_G(v)|$ para cada vértice, contando al propio $v$. Sea $M$ una cota del número de vecinos comunes $w$ de los extremos de cualquier arista presente $uv$ para los que $uvw\notin H$. Con esqueleto completo podemos tomar

$$
M=n-2-\delta_2(H).
\tag{1}
$$

Contamos únicamente ternas de vértices distintos. Las distancias de edición de aristas o caras cuentan conjuntos sin orden.

Lee [1, Proposición 1.7] construyó obstrucciones con cuatro colores y codegrado $3n/4-O(1)$. Zheng [7] mejoró la cota superior fraccional y, mediante la reducción de Lee, obtuvo la cota superior entera $0.8579n$. Delcourt, Lesgourgues y Postle [2, Corolario 1.6] probaron que el codegrado $(3/4+\epsilon)n$ basta para cada $\epsilon>0$ fijo y todo orden admisible $n$ suficientemente grande. La obstrucción de Lee es una congruencia sobre pares. Nuestro primer resultado usa esa congruencia para determinar la corrección entera y describir los hipergrafos inmediatamente por debajo del umbral.

Para una coloración $c:V\to\mathbb F_2^2$, el *soporte completo de Lee* sobre $G$ consta de los triángulos $uvw$ de $G$ tales que $c(u)+c(v)+c(w)\ne0$. Los tres colores no nulos se numeran $1,2,3$. Una arista presente tiene peso $2$ si su tipo es $00$ o si sus extremos tienen colores no nulos distintos, peso $-1$ si exactamente un extremo tiene color cero y peso $0$ en los demás casos. La suma de estos pesos módulo cuatro es la *carga de Lee* de $E$. La suma de pesos de un triángulo vale dos módulo cuatro precisamente cuando sus colores suman cero. Los tipos excluidos son $000$, $0ii$ para $i>0$ y $123$.

**Teorema 1.1 (umbral exacto).** Para todo $n\equiv1,3\pmod6$ suficientemente grande, el menor codegrado mínimo que garantiza un sistema de ternas de Steiner es

$$
n-1-\left\lceil\frac n4\right\rceil
=\left\lfloor\frac{3n}{4}\right\rfloor-1.
\tag{2}
$$

**Teorema 1.2 (estabilidad de caras).** Para los mismos órdenes, sea $H$ un hipergrafo sin sistema de ternas de Steiner y sea $M$ como en (1). Si $M\le51n/200$, existe una coloración cuyas clases tienen tamaño a lo sumo $M$, cuyo soporte completo de Lee sobre $K_n$ contiene a $H$ y cuya carga sobre $E(K_n)$ es dos. Existe un soporte completo de Lee extremal $H_*$ sobre $V$, de codegrado mínimo $\lfloor3n/4\rfloor-2$, que satisface

$$
|H\mathbin{\triangle}H_*|
\le \frac{\binom n2}{3}(4M-n+2)+(4M-n)\binom{n-1}{2}.
\tag{3}
$$

**Corolario 1.3 (obstrucciones maximales).** Bajo las hipótesis del Teorema 1.2, si $H$ es maximal por inclusión entre los hipergrafos sin sistema de ternas de Steiner sobre $V$, entonces es el soporte completo de Lee de una coloración como la del teorema.

En particular, $\delta_2(H)\ge(3/4-\xi)n-2$ con $0\le\xi\le1/200$ da distancia $O(\xi n^3+n^2)$ en (3). Zheng [3, Pregunta 5.19] preguntó por la estabilidad cerca de la construcción de Lee y señaló la barrera de paridad de esa construcción. El Teorema 1.2 da estabilidad cuantitativa por edición para hipergrafos sin un diseño entero sobre el esqueleto completo.

La sección 2 recupera los colores de Lee a partir de un potencial sobre las aristas. En el esqueleto completo, el artículo A produce ese potencial cuando falla la descomposición. La sección 3 parte de un potencial en un esqueleto incompleto y usa los colores recuperados para controlar las aristas ausentes e identificar sus bloques en el caso de igualdad. Las secciones 4 y 5 caracterizan cuáles de esos modelos se descomponen. La sección 6 utiliza el criterio reticular del artículo A [4] para transferir una prueba de descomposición desde un complejo de referencia próximo.

## 2. Reconocimiento y esqueleto completo

### 2.1. Reconocimiento de un potencial módulo cuatro

Un potencial es una función $\ell:E\to\mathbb Z/4\mathbb Z$. Su valor en un triángulo es la suma de los tres pesos. Llamamos malo para $\ell$ a un triángulo del grafo cuya suma es dos.

**Lema 2.1 (reconocimiento).** Supongamos que $3M+6D<n$, que $\ell$ toma un valor par en todo triángulo del grafo, que vale cero en cada miembro de $H$ y que vale dos en algún triángulo del grafo. Existe una coloración de cuatro colores cuyo potencial tiene las mismas sumas que $\ell$ en todos los triángulos del grafo. Si $c_i$ denota el tamaño de su clase $i$, entonces

$$
n+1\le c_i+3M+2D,\qquad c_i+2\le M+2D
\quad (0\le i\le3).
\tag{4}
$$

En particular, cada $c_i\ge4D+2$.

**Demostración.** La reducción módulo dos divide los vértices en dos clases de paridad. Veremos que una conmutación deja un solo patrón de signos en la clase menor y que la mayor se divide en tres clases. Los signos entre las cuatro clases darán los pesos de Lee.

Reducimos $\ell$ módulo dos. Fijamos $v_0$ y definimos $a(u)$ como la suma a lo largo de un camino de $v_0$ a $u$ de longitud a lo sumo dos, con el camino vacío en $v_0$. Dos caminos distintos de longitud dos forman un ciclo de longitud cuatro. Sumamos las cuatro ecuaciones de los triángulos que se obtienen al añadir un vecino común a las aristas del ciclo. Cada arista hacia ese vecino aparece dos veces, de modo que la suma en el ciclo es cero módulo dos. Una arista directa y un camino de dos aristas dan la misma suma por la ecuación del triángulo que forman.

Sea $uv$ una arista presente cuyos extremos son distintos de $v_0$. Evaluamos $a(u)$ y $a(v)$ por caminos que pasan por un vecino común de $v_0,u,v$. La arista común que sale de $v_0$ se cancela y la ecuación del triángulo sobre $uv$ da la identidad buscada. Para una arista que sale de $v_0$ basta usar el camino directo. En ambos casos $\ell(uv)\equiv a(u)+a(v)\pmod2$. Los vecinos comunes existen porque $4D<n$. Escribimos $\ell(uv)=a(u)+a(v)+2f(uv)$ con $f(uv)\in\mathbb F_2$. El indicador de que un triángulo es malo es

$$
h(uvw)=f(uv)+f(uw)+f(vw)+a(u)+a(v)+a(w).
\tag{5}
$$

La conmutación de $f(uv)$ a $f(uv)+g(u)+g(v)$ conserva (5). También lo conserva complementar simultáneamente todos los $a(u)$ y todos los $f(uv)$.

**Vértices gemelos y clases de paridad.** Llamamos gemelos a $u,v$ si tienen la misma paridad y $f(ux)+f(vx)$ es constante sobre su vecindad común. Sean $W_0,W_1$ las dos partes que determina esa suma de filas. Para una arista presente $xy$ en la vecindad común,

$$
h(uxy)+h(vxy)=a(u)+a(v)+\mathbf1_{W_1}(x)+\mathbf1_{W_1}(y).
$$

Si $u,v$ tienen igual paridad y no son gemelos, cada arista presente entre las partes pertenece exactamente a uno de sus dos enlaces malos. Si las paridades son opuestas, lo mismo vale para las aristas presentes dentro de cada parte. Para acotar una parte, fijamos un vértice de la otra parte en el primer caso, o de la misma en el segundo. Los dos cupos de completaciones malas y su vecindad cerrada en el grafo de aristas ausentes dan la cota $2M+D$. El tamaño total es al menos $n-2D$. Por tanto, un par de vértices que no son gemelos satisface $n\le4(D+M)$ y el tamaño de sus dos partes difiere en a lo sumo $4(D+M)-n$.

Ponemos $S_{uv}=(-1)^{f(uv)}$ en las aristas de $G$ y cero fuera de ellas, y $P=\operatorname{diag}((-1)^{a(u)})$. Por (5), sobre una arista la magnitud de $(SPS)_{uv}$ es el número de vecinos comunes menos el doble del número de completaciones malas. Por tanto, es al menos $n-2(D+M)$. La entrada de $S^2$ es la diferencia entre los tamaños de las partes. Al desarrollar la traza se obtiene $\|SPS\|_{\mathrm F}^2=\operatorname{tr}(PS^2PS^2)\le\|S^2\|_{\mathrm F}^2$. Supongamos que ninguna arista tiene extremos gemelos. Sean $d=D/n$ y $z=(D+M)/n$. Hay al menos $(1-d)n^2$ pares ordenados presentes. En ellos, la magnitud de la entrada de $S^2$ no supera $(4z-1)n$. Hay a lo sumo $dn^2$ pares ordenados ausentes, incluida la diagonal, y sus entradas tienen magnitud a lo sumo $n$. Contamos estas contribuciones en las normas de Frobenius y dividimos por $n^4$:

$$
(1-d)(1-2z)^2\le d+(4z-1)^2.
$$

La diferencia entre ambos miembros es $4z(1-3z)-d(1+(1-2z)^2)$. Como $z\ge1/4$ y $z+d<1/3$, el primer término excede $3d$ y la cantidad que se resta es a lo sumo $5d/4$. Existe, pues, una arista cuyos extremos son gemelos.

Las dos clases de paridad son no vacías. Si hubiera una sola clase, la suma de (5) sobre un tetraedro con un triángulo malo fijo obligaría a que cada vecino común de los tres vértices diera al menos un triángulo malo sobre una de las tres aristas. Los tres enlaces suman a lo más $3M$ elementos, pero hay al menos $n-3D>3M$ vecinos comunes. Sea $A$ la clase menor y tomemos $a=1$ en ella. En una arista con extremos gemelos, todos los vecinos comunes de una de las dos paridades dan triángulos malos. Esa clase ha de ser $A$, ya que $n/2-2D>M$. La constante de las filas de los gemelos es, por tanto, el signo de su arista y $|A|\le M+2D$. Para acotar inferiormente $|A|$ tomamos $u\in A$ y un triángulo $uvw$ con $v,w\notin A$ y $h(uvw)=0$. Se puede elegir $w$ porque $M+2D<n/3$. Para cada $x\notin A$ adyacente a $u,v,w$ con $h(uvx)=h(vwx)=0$, la identidad del tetraedro da $h(uwx)=1$. Quedan al menos $n-|A|-3D-2M$ vértices así. Son completaciones malas de $uw$, de modo que $n-|A|-3D-2M\le M$. De $3M+6D<n$ resulta $|A|>3D$.

**Normalización de la clase menor.** Supongamos que un triángulo de $A$ tiene suma de signos impar. Por conmutación, los tres signos pueden hacerse iguales a uno. Extendemos el triángulo a una clique presente de $A$ de tamaño máximo para la cual una conmutación hace que todos los signos sean uno. Sea $k\ge3$ su tamaño. Una columna de $A$ que incide en todas las filas tiene ambos signos, pues una columna constante podría conmutarse y añadirse a la clique. En una columna de $A$ con entradas ausentes completamos esas entradas de manera que aparezcan ambos signos, conservando las entradas presentes. Fuera de $A$ completamos arbitrariamente. Contamos por columna los indicadores malos de los pares de raíces, sin orden. En $A$ el indicador es uno cuando los signos son opuestos. Fuera de $A$ es uno cuando coinciden. Si los signos aparecen $j,k-j$ veces, los recuentos respectivos son $j(k-j)$ y $\binom j2+\binom{k-j}2$.

Para $k=3$ las proporciones correspondientes son al menos $2/3$ y $1/3$. Para $k\ge4$ son al menos $2/k$ y $(k-2)/(2(k-1))$. La media ponderada, con peso $|A|/n$ para la primera, es al menos $1/3$, como se ve al evaluar en $|A|/n=0$ y $1/3$. Algún par de raíces tiene, por tanto, al menos $n/3$ entradas malas en la tabla completada. Su fila verdadera de vecinos comunes tiene a lo sumo $M$ entradas malas y se añadieron a lo sumo $2D$ entradas. Esto es imposible. En consecuencia, cada triángulo presente dentro de $A$ tiene suma de signos par.

Para un par presente $u,v\in A$, afirmamos que $f(ux)+f(vx)=f(uv)$ en todo vecino común $x$. Si fallara, habría un triángulo $uvx$ de suma impar con $x\notin A$. En un vecino común $y$ de $u,v,x$ situado fuera de $A$, los tres indicadores malos de los triángulos que pasan por $y$ suman uno por (5). Si $y\in A$, la cara $uvy$ es mala por la paridad de signos ya establecida. Se repite así la contradicción de los tres enlaces, lo que prueba la identidad en las aristas de la clase menor.

La relación de gemelos es transitiva. Las constantes de las filas se componen en la vecindad común de tres vértices, de tamaño al menos $n-3D$. Si el par resultante no fuera gemelo, la cota sobre las partes daría $n-3D\le2M+D$, que la región excluye. Como $|A|>2D$, el grafo $G[A]$ es conexo y todo $A$ forma una clase de gemelos. Fijamos una raíz en $A$ y definimos $g$ sobre $A$ mediante las constantes de la fila de la raíz con la de cada vértice. Para $x$ fuera de $A$ extendemos por $g(x)=g(u)+f(ux)$ con cualquier vecino $u\in A$. Las constantes de las filas garantizan la independencia de esa elección. La identidad orientada en las aristas de la clase menor da también $f(uv)=g(u)+g(v)$ en ellas. Conmutando mediante $g$ queda $f=0$ en toda arista presente que toca $A$.

**Las tres clases de la paridad mayoritaria.** Un triángulo de la clase mayoritaria no puede tener suma de signos impar y una arista de signo cero. En un vecino común fuera de $A$ los tres indicadores malos suman uno. En un vecino común dentro de $A$, la arista raíz de signo cero da un triángulo malo. Esto vuelve a contradecir la cota de los tres enlaces. Por tanto, una arista de signo cero en la clase mayoritaria tiene filas de signos iguales en toda su vecindad común. Recíprocamente, para una arista con extremos gemelos de la clase mayoritaria, la constante de las filas es cero al evaluarla en un vecino común de $A$. Su signo es cero por la orientación de las aristas con extremos gemelos.

Cada clase mayoritaria de gemelos tiene tamaño a lo sumo $M+2D$. Para verlo, contamos las completaciones malas de un par formado por un vértice de la clase y un vecino en $A$. Para dos clases distintas con centros $u,v$, la parte donde la suma de filas es uno está contenida en la unión de las clases, pues dos signos distintos hacen que uno de ellos sea cero en una arista de la clase mayoritaria. La parte de suma cero tiene tamaño a lo sumo $2M+D$. La suma de los tamaños de ambas clases es al menos $n-2M-3D$. Una de ellas excede $D$, por lo que existe una arista entre ambas. Cada vértice de la clase mayoritaria fuera de esas dos clases y adyacente a ambos extremos es una completación mala. Así, la clase mayoritaria fuera de cualesquiera dos clases de gemelos tiene tamaño a lo sumo $M+2D$. La clase de paridad mayor $V\setminus A$ tiene más de $2n/3$ vértices y cada clase de gemelos tiene menos de $n/3$, de modo que hay al menos tres. Si hubiera cuatro, los complementos de dos pares disjuntos de clases cubrirían la clase de paridad mayoritaria, aunque cada complemento tiene tamaño menor que $n/3$. Hay exactamente tres clases de gemelos. Damos a $A$ el color cero. El $f$ normalizado vale uno exactamente en las aristas presentes entre clases positivas distintas. Al sustituir en (5) obtenemos el patrón de Lee.

**Tamaños de las clases.** Para $v\in C_i$ sean $A_k(v)=C_k\setminus N_G(v)$ y $x_{ik}=c_i^{-1}\sum_{v\in C_i}|A_k(v)|$. Así, $\sum_k x_{ik}\le D$ y $x_{ii}\ge1$. Para colores extremos $i,j$, el único color que da completaciones malas es $k=i+j$. Todo par presente de esos colores tiene a lo sumo $M$ vecinos comunes en $C_k$, de modo que

$$
|A_k(u)|+|A_k(v)|\ge c_k-M.
\tag{6}
$$

Cuando las clases de ambos extremos exceden $2D$, existe un acoplamiento sobre los pares presentes con marginales uniformes. Un conjunto de más de $D$ vértices a la izquierda alcanza toda la clase derecha. Un conjunto no vacío de a lo sumo $D$ vértices tiene masa menor que un medio y su vecindad tiene masa mayor que un medio. Para los pares de igual color usamos dos copias de la clase. Promediando obtenemos $x_{ik}+x_{jk}\ge c_k-M$.

Verificamos la condición sobre los tamaños. Un par de clases positivas distintas da $n\le4(D+M)$ por la cota sobre las partes de las filas de vértices que no son gemelos, y por tanto $12D<n$. Si una clase positiva $k$ tuviera $c_k\le2D$, la cota inferior para la suma de dos tamaños obligaría a que las otras dos clases positivas $i,j$ excedieran $2D$. Promediamos (6) para los cinco pares de colores $00,ii,jj,0i,0j$ con coeficientes $1,1,1,2,2$. Las tres cotas de fila dan $3c_0+2c_i+2c_j\le6D+7M$. Pero $c_0+c_i+c_j\ge n-2D$ y $c_i+c_j\le2(M+2D)$. De aquí se sigue $3n\le16D+9M$, en contradicción con $3M+6D<n$. Por ello podemos promediar (6) para todos los pares.

Para $k=0$ sumamos las cuatro desigualdades de igual color con coeficiente un medio. Para $k>0$ los pares de extremos son $\{0,k\}$ y $\{i,j\}$, donde $i,j$ son los otros dos colores. Sumamos ambas desigualdades. En los dos casos se obtiene

$$
2(c_k-M)\le\sum_i x_{ik}.
\tag{7}
$$

Fijamos $C_a$ y sumamos (7) sobre $k\ne a$. Las cotas de fila y $x_{aa}\ge1$ dan $2(n-c_a-3M)\le4D-1$. Redondear da la primera desigualdad de (4). Para la segunda elegimos un par que completa al color $a$ y cuyos colores extremos difieren de $a$. Para $a=0$ usamos $11$ y para $a>0$ usamos los otros dos colores positivos. Cada una de las dos medias en la columna $a$ es a lo sumo $D-1$. Por tanto, $c_a-M\le2D-2$. Como $3M+6D<n$, la primera desigualdad de (4) da $c_a\ge n+1-3M-2D>4D+1$. Por integridad, $c_a\ge4D+2$. $\square$

### 2.2. El criterio de descomposición

Sea $L$ el retículo entero generado por los vectores de incidencia de los triángulos permitidos en $\mathbb Z^E$. Sea $B$ el retículo de vectores con suma par en cada vértice y suma total divisible por tres. Escribimos

$$
\alpha=\frac{137}{637},\qquad \beta=\frac{137}{500}.
$$

El artículo A [4, Teorema 1.1] demuestra que, para $\sigma>0$ fijo y $n$ suficientemente grande, la condición

$$
\frac{D}{\alpha n}+\frac{M}{\beta n}\le1-\sigma
\tag{8}
$$

garantiza que existe una descomposición exactamente cuando $\mathbf1_E\in L$. También muestra que $B/L$ tiene orden a lo sumo dos y que un carácter módulo cuatro detecta su clase no trivial. El resultado de generación ordinaria de [4, sección 4] prueba que los triángulos del grafo generan $B$. El argumento se aplica para $n\ge54\cdot10^9$ bajo (8), como queda registrado en el suplemento formal [8].

**Proposición 2.2.** Supongamos que se cumplen (8) y $3M+6D<n$, todos los grados del grafo son pares y $3\mid |E|$. Para $n$ suficientemente grande, el complejo carece de descomposición si y solo si una coloración como la del Lema 2.1 contiene sus caras en el soporte completo de Lee y da a $E$ carga dos.

**Demostración.** Si no existe descomposición, por el artículo A tenemos $\mathbf1_E\in B\setminus L$. El carácter detector vale dos en $\mathbf1_E$ y cero en los triángulos permitidos. Toma valores pares en los triángulos del grafo. Al menos uno de ellos tiene valor dos, pues dichos triángulos generan $B$. El Lema 2.1 da una coloración de Lee con las mismas sumas en cada triángulo del grafo. La igualdad en los generadores implica la igualdad en $B$ y, en particular, en $\mathbf1_E$. Esto da la carga requerida. Recíprocamente, una descomposición hipotética daría suma cero módulo cuatro al sumar los pesos por caras, mientras que la suma por aristas es dos. $\square$

### 2.3. Codegrado forzante y ejemplos extremales

**Demostración del Teorema 1.1.** Para $G=K_n$ tomamos $D=1$. Si $n\ge200$ y $M\le51n/200$, entonces

$$
\frac{1}{\alpha n}+\frac{M}{\beta n}
\le\frac{637/200+500(51/200)}{137}<1-\frac1{25},
\qquad 3M+6<n.
\tag{9}
$$

**Cota superior.** La congruencia de admisibilidad garantiza la divisibilidad ordinaria. Si no hay sistema de ternas de Steiner, la Proposición 2.2 da la coloración. Dos vértices distintos de $C_1$ prohíben toda completación en $C_0$. Para un color positivo $i$, un vértice de cada uno de los otros colores positivos forma un par que prohíbe todo $C_i$. Así, $c_i\le M$ para cada $i$ y $M\ge\lceil n/4\rceil$. El codegrado $n-1-\lceil n/4\rceil$ da $M\le\lceil n/4\rceil-1$, lo que demuestra la cota superior del Teorema 1.1.

**Optimalidad.** Sea $b=\lceil n/4\rceil$ y tomemos los tamaños de la Tabla 1.

| $n\bmod 8$ | $(c_0,c_1,c_2,c_3)$ | Paridad de los tamaños |
|:--:|:--|:--|
| $1$ | $(b-3,b,b,b)$ | par, impar, impar, impar |
| $3$ | $(b-1,b,b,b)$ | par, impar, impar, impar |
| $5$ | $(b,b-1,b-1,b-1)$ | par, impar, impar, impar |
| $7$ | $(b-1,b,b,b)$ | impar, par, par, par |

*Tabla 1. Soportes completos de Lee en el codegrado inmediatamente inferior al umbral.*

En el soporte completo de Lee, cada par prohíbe las completaciones en una clase. Se prohíben a lo sumo $b$ completaciones y uno de los pares ya considerados prohíbe exactamente $b$. El codegrado mínimo es, por tanto, $n-2-b$. El peso total de las aristas del grafo completo antes de reducir módulo cuatro es

$$
\begin{aligned}
2\binom{c_0}{2}-c_0(n-c_0)+2(c_1c_2+c_1c_3+c_2c_3)
={}&c_0(2c_0-n-1)\\
&+2(c_1c_2+c_1c_3+c_2c_3).
\end{aligned}
\tag{10}
$$

Si $n\equiv1,3\pmod8$, el entero $b$ es impar. La clase cero tiene tamaño par ($b-3$ o $b-1$), de modo que ambos factores del primer término del lado derecho de (10) son pares. Las tres clases positivas son impares y el segundo término vale dos módulo cuatro. Si $n\equiv5\pmod8$, $b$ es par. Ahora $c_0=b$ es par y las tres clases positivas tienen tamaño impar $b-1$, lo que da los mismos residuos. Si $n\equiv7\pmod8$, $b$ es par, de modo que $c_0=b-1$ es impar. Las tres clases positivas son pares y el segundo término se anula módulo cuatro. Como $4\mid n+1$, el factor $2c_0-n-1$ vale dos módulo cuatro y multiplicar por el impar $c_0$ conserva ese residuo. Cada construcción tiene carga dos y carece de sistema de ternas de Steiner. Junto con la cota superior, esto demuestra el Teorema 1.1. $\square$

### 2.4. Edición de caras y maximalidad

**Demostración del Teorema 1.2.** La coloración obtenida a partir de (9) satisface $n-3M\le c_i\le M$. Sea $H_c$ su soporte completo de Lee. Fijemos un par cuyo color de completación mala sea $i$. Todos los vértices de $C_i$ salvo los extremos del par dan ternas fuera de $H_c$. Esto consume al menos $c_i-2$ de las $M$ completaciones ausentes permitidas en ese par. Por tanto, a lo sumo $M-(c_i-2)\le4M-n+2$ caras de $H_c\setminus H$ contienen el par. Como cada cara contiene tres pares,

$$
|H_c\setminus H|\le \frac{\binom n2}{3}(4M-n+2).
\tag{11}
$$

Sean $(a_i)$ los tamaños de las clases en la fila correspondiente de la Tabla 1. Al trasladar vértices de las clases excedentes a las deficitarias se cambia el color de a lo sumo $\sum_i(c_i-a_i)_+$ vértices. Dado que $c_i\le M$ y $a_i\le\lceil n/4\rceil\le M$, esa suma no supera $\sum_i(M-a_i)=4M-n$. Cada cambio de color solo afecta a las ternas que contienen el vértice, cuyo número es $\binom{n-1}{2}$. Al añadir esta cota a (11) se obtiene (3). $\square$

**Demostración del Corolario 1.3.** Sea $H_c$ el soporte completo de Lee de la coloración del Teorema 1.2. Cada cara de $H_c$ tiene carga cero y el conjunto completo de aristas tiene carga dos. Un sistema de ternas de Steiner en $H_c$ igualaría ambas sumas. Por tanto, $H_c$ carece de tal sistema. Como contiene a $H$, la maximalidad por inclusión da $H=H_c$. $\square$

### 2.5. Cotas de orden en función del artículo A

Sea $N_A(\sigma)$ cualquier umbral de orden de [4, Teorema 1.1] para la holgura $\sigma$.

**Corolario 2.3.** Para $n\equiv1,3\pmod6$, los Teoremas 1.1 y 1.2 y el Corolario 1.3 son válidos siempre que $n\ge\max\{N_A(1/25),54\cdot10^9\}$. Con holgura $1/25$, el criterio de densidad en el esqueleto completo se cumple desde el orden 74 para la cota forzante y desde el orden 154 para la estabilidad.

**Demostración.** Para el esqueleto completo, la expresión a la izquierda de (8) es $(637+500M)/(137n)$. Para la cota forzante del Teorema 1.1, $M\le\lceil n/4\rceil-1=\lfloor(n-1)/4\rfloor$. En particular, $4M\le n-1$, lo que da $3M+6<n$ en todo el intervalo indicado. La expresión de densidad no supera $(125+512/n)/137$, que vale a lo sumo $24/25$ para $n\ge79$. El único orden admisible entre 74 y 78 es 75. Allí $M\le18$ y $(637+500\cdot18)/(137\cdot75)<24/25$. Las dos hipótesis de orden proporcionan respectivamente el criterio reticular de [4, Teorema 1.1] y los generadores ordinarios de [4, sección 4]. Podemos aplicar la Proposición 2.2. El argumento de la sección 2.3 da la cota forzante y la construcción de la Tabla 1 da su optimalidad.

Para la estabilidad, $M\le51n/200$ da $3M+6<n$ para todos los órdenes considerados. La expresión de densidad no supera $(255/2+637/n)/137$, que vale a lo sumo $24/25$ para $n\ge159$. El único orden admisible entre 154 y 158 es 157. Allí $M\le40$ y $(637+500\cdot40)/(137\cdot157)<24/25$. La Proposición 2.2 y el argumento de la sección 2.4 dan ambas conclusiones. $\square$

Para la holgura fija $1/25$, los cortes 74 y 154 son los menores umbrales enteros para los respectivos criterios de densidad. El criterio falla en $n=73$ con $M=18$ y en $n=153$ con $M=39$, respectivamente. Las cotas totales de orden aún dependen de $N_A(1/25)$, que [4] deja sin especificar.

## 3. Estabilidad en un esqueleto mixto

El grafo de aristas ausentes es el complemento del esqueleto sobre pares de vértices distintos. Sus vecindades cerradas incluyen al propio vértice. Un modelo de igualdad tiene cuatro clases de color de tamaño $tr$ y tres sistemas de aristas ausentes.

| Pares | Aristas ausentes |
|:--|:--|
| Dentro de cada $C_i$ | Una unión de $t$ cliques de tamaño $r$ |
| Entre $C_0$ y $C_i$, $i>0$ | Pares completos de bloques correspondientes de tamaño $r$. Del lado de $C_i$ se usan sus bloques internos |
| Entre colores positivos distintos | Una unión de $t$ ternas de bloques de tamaño $r$ emparejados. En cada terna faltan los tres pares cruzados completos |

*Tabla 2. Aristas ausentes del esqueleto de un modelo de igualdad. Cada emparejamiento con $C_0$ puede usar su propia partición de $C_0$. Los tres pares de colores positivos usan las mismas particiones.*

Denotamos por $\mathcal L(t,r)$ estos esqueletos con sus soportes completos de Lee. Para cada vértice, el conjunto de vecinos ausentes en cada color es un bloque de tamaño $r$. En su propio color esta vecindad es cerrada, por lo que cuenta al vértice mismo. Así, $n=4tr$ y $D=4r$. Los conjuntos de vecinos ausentes de los extremos de una arista presente son disjuntos en el color de completación mala. Los $2r$ vértices excluidos de ese color dan $M=(t-2)r$ cuando $t>2$.

**Teorema 3.1 (estabilidad por edición mixta).** Fijemos $\eta>0$. Supongamos que $(G,H)$ y un potencial satisfacen las hipótesis del Lema 2.1 y que $D\ge\eta n$. Sea $s=2D+4M-n$. Existen $\delta_\eta,C_\eta>0$ tales que, si $s\le\delta_\eta n$, entonces $s\ge0$ y hay un entero positivo $t$ que satisface

$$
\left|n/D-t\right|\le C_\eta\sqrt{s/n}.
\tag{12}
$$

Tras eliminar menos de $4t$ vértices, el complejo difiere de un miembro de $\mathcal L(t,r)$ sobre los vértices restantes en a lo sumo $C_\eta\sqrt{s/n}\,n^2$ aristas del esqueleto y $C_\eta\sqrt{s/n}\,n^3$ caras. Si $s=0$, el complejo ya tiene esa forma y se conservan todos los vértices.

### 3.1. Promedio de la cota de completaciones

**Demostración del Teorema 3.1.** Usamos la coloración del Lema 2.1. Para cada par de colores $i,j$ ponemos $k=i+j$ y definimos la holgura media del par y las holguras de fila y columna por

$$
g_{ij}=x_{ik}+x_{jk}-(c_k-M),\qquad
r_i=D-\sum_k x_{ik},\qquad
q_k=\sum_i x_{ik}-2(c_k-M).
$$

Estos números son no negativos por la cota de fila y (6)–(7). Cada $q_k$ suma las holguras de completación correspondientes, con coeficiente un medio en los pares de igual color. Al sumar las holguras de filas y columnas se cancelan todos los grados medios:

$$
\sum_i r_i+\sum_k q_k=4D-2n+8M=2s.
\tag{13}
$$

En particular, $s\ge0$.

Necesitamos un acoplamiento con marginales uniformes en los colores de los extremos $i,j$ que asigne una fracción definida de la masa a cada par presente. Si $i=j$ usamos dos copias de la clase. Primero asignamos masa $2/(3c_ic_j)$ a cada par presente. La demanda restante de cada vértice izquierdo está entre $1/(3c_i)$ y $1/c_i$, y las cotas del lado derecho son análogas. Un conjunto $S$ de más de $D$ vértices izquierdos tiene por vecindad toda la clase derecha. Un conjunto no vacío de a lo sumo $D$ vértices tiene demanda restante a lo sumo $D/c_i\le1/4$ y alcanza al menos $c_j-D$ vértices derechos. La capacidad restante de estos es al menos $(c_j-D)/(3c_j)\ge1/4$. Ambos lados tienen el mismo total restante. La forma de transporte del teorema de Hall completa el acoplamiento. Cada par presente recibe masa al menos $2/(3c_ic_j)$.

Para cada arista presente $uv$, sea $F(uv)$ el número de completaciones prohibidas y $Z(uv)$ el número de las que tienen suma de colores no nula. Todo vecino común en $C_k$, donde $k=c(u)+c(v)$, es una completación prohibida. Por inclusión y exclusión,

$$
\begin{aligned}
h(uv)&=|A_k(u)|+|A_k(v)|-(c_k-M)\\
     &=|A_k(u)\cap A_k(v)|+Z(uv)+M-F(uv).
\end{aligned}
\tag{14}
$$

Los tres términos son no negativos. La media de $h$ en el acoplamiento para $i,j$ es $g_{ij}$. La suma sobre esos pares ordenados es, por tanto, a lo sumo $3c_ic_jg_{ij}/2$. Sumamos sobre los pares ordenados de colores. Un par de colores iguales aparece una vez y contribuye la mitad de su holgura a la columna $q_k$. Cada par de colores distintos aparece en ambas orientaciones y contribuye su holgura una vez. Por ello, $\sum_{i,j} g_{ij}=2\sum_k q_k$. Dividimos por dos para contar cada arista una sola vez. Con $c_{\max}=\max_i c_i$, se obtiene

$$
\sum_{uv\in E}h(uv)\le 3c_{\max}^2s.
\tag{15}
$$

Una terna de suma de colores cero con exactamente dos aristas ausentes contribuye una vez a la intersección, en su única arista presente. Un triángulo prohibido del grafo con suma de colores no nula contribuye a $Z$ en sus tres aristas. Si $X,Y$ denotan las respectivas familias, resulta $|X|+3|Y|\le3c_{\max}^2s$.

### 3.2. Grados en cada color

Sean $r_*=D/4$ y $y_i=c_i-n/4$. Las cotas de los grados medios e individuales que usaremos son

$$
|y_i|=O(s),\qquad
|x_{ik}-r_*|=O(s),\qquad
\sum_{v,k}\bigl||A_k(v)|-r_*\bigr|=O(sn).
\tag{16}
$$

Por (13), cada $r_i,q_k$ es a lo sumo $2s$ y cada $g_{ij}$ es a lo sumo $4s$. La reciprocidad da $c_i x_{ij}=c_j x_{ji}$. Las ecuaciones diagonales dan $2x_{ii}=c_0-M+g_{ii}$. La ecuación de $0i$ determina $x_{0i}+x_{ii}$. En una columna de completación positiva $i$, la ecuación de los otros dos colores positivos $j,k$ determina $x_{ji}+x_{ki}$. En particular, la fila cero da $|c_0-n/4|\le6s$. Para $s\le n/48$, sustituimos en la fila $i>0$ las ecuaciones de $0i$ y del par positivo complementario y obtenemos

$$
\bigl|(2-D/n)y_i-(x_{ji}-x_{ij})-(x_{ki}-x_{ik})\bigr|\le60s,
$$

donde $j,k$ son los otros colores positivos. Por (4), $x_{ij}/c_j\le1/4$. Aplicando la reciprocidad, la suma de las diferencias absolutas de fila queda acotada por $\max_a |y_a|$. Como $D/n\le1/8$, resulta $|y_i|\le70s$. Las ecuaciones de completación y de fila dan entonces $|x_{ik}-r_*|\le260s$. Ambas cotas también se cumplen para $s>n/48$ por $0\le c_i\le n$ y $0\le x_{ik}\le D$.

Para la cota individual fijamos $i,k$ y tomamos $j$ con $i+j=k$. En las posiciones de los dos colores de los extremos consideramos las desviaciones $|A_k(u)|-x_{ik}$ y $|A_k(v)|-x_{jk}$. Sean $U,V$ esas desviaciones al elegir independientemente un vértice uniforme en cada posición. En pares presentes, $U+V=h(uv)-g_{ij}$. Como $h$ es no negativa y cada par presente tiene masa de transporte al menos $2/(3c_ic_j)$, los pares presentes aportan a $\mathbb E|U+V|$ a lo sumo $3g_{ij}/2+g_{ij}=O(s)$.

En los pares ausentes, el aporte de $|U|$ es a lo sumo $(D/c_j)\mathbb E|U|$, pues a cada vértice de la primera posición le faltan a lo sumo $D$ vértices de la segunda. El aporte de $|V|$ es a lo sumo $(D/c_i)\mathbb E|V|$. Ambos coeficientes son a lo sumo $1/4$. La independencia y la media cero dan $\mathbb E|U|\le\mathbb E|U+V|$ al condicionar en la primera posición. Condicionar en la segunda da la cota de $\mathbb E|V|$. Su suma está, pues, acotada por el doble del aporte de los pares presentes más a lo sumo la mitad de esa misma suma. Restando este último término resulta $\mathbb E|U|+\mathbb E|V|=O(s)$. Sumamos sobre $i,k$ y sustituimos $x_{ik}$ por $r_*$ para obtener (16).

### 3.3. Extracción de los bloques

Tratamos primero $s>0$. Elegimos $\delta=O_\eta(s/n)$ suficientemente grande para acotar las cantidades normalizadas en (15)–(16), y ponemos $\varepsilon=\sqrt{\delta}$ y $\rho=\eta/4$. Retiramos provisionalmente todo vértice cuyo grado de aristas ausentes hacia algún color difiera de $r_*$ en más de $\varepsilon n$, o que pertenezca a más de $\varepsilon n^2$ ternas de $X$. La desviación total de los grados y el recuento de incidencias de $X$ muestran que se retiran a lo sumo $4\varepsilon n$ vértices. Cada fila retenida hacia un color tiene tamaño $r_*\pm5\varepsilon n$, con $r_*\ge\rho n$. Cada vértice retenido pertenece a lo sumo a $\varepsilon n^2$ ternas defectuosas. Usamos el mismo conjunto de vértices retenidos en todas las extracciones.

**Dentro de la clase cero.** Una terna defectuosa de tipo $000$ es un camino inducido de longitud dos en el grafo de aristas ausentes. Elegimos un pivote cuya vecindad cerrada actual tenga tamaño al menos $r_*/2$. Completamos esa vecindad a una clique en el grafo de aristas ausentes y suprimimos sus aristas hacia el resto. Cada edición da un camino inducido distinto que pasa por el pivote. El pivote es el vértice central para una adición interna y un extremo para una supresión cruzada. El coste es a lo sumo $\varepsilon n^2$ por pivote. Hay a lo sumo $2/\rho$ pivotes. Un vértice del resto final perdió al menos $r_*/4$ vecinos hacia los bloques extraídos, pues partió con al menos $r_*-5\varepsilon n$ y terminó por debajo de $r_*/2$. Estas pérdidas son supresiones cruzadas ya contadas. El resto tiene, por tanto, tamaño $O_\eta(\varepsilon n)$. Lo asignamos a los bloques con el mismo orden de coste medido en pares. Cada edición cambia la suma de desviaciones de grados cerrados en a lo sumo dos. Una clique resultante de tamaño $b\ge r_*/2$ contribuye $b|b-r_*|$. De aquí resulta que cada bloque tiene tamaño $r_*+O_\eta(\varepsilon n)$.

**Una clase positiva y sus bloques correspondientes en la clase cero.** Sean $U,V$ las clases retenidas cero y positiva. En el grafo de aristas ausentes escribimos $V=P\cup R$, donde $P$ ya fue extraído. Si $R$ supera $K_\rho\varepsilon n$, al promediar sobre $U$ encontramos un pivote $u$ con al menos $a\ge\rho |R|/2$ vecinos ausentes en $R$. Sea $b$ su número de vecinos ausentes en $P$. Un par presente entre esos dos conjuntos da un defecto $0ii$ que pasa por $u$. A lo sumo $q\varepsilon n^2$ aristas ausentes cruzan de los $q$ bloques anteriores al resto. Por tanto, $ab\le(q+1)\varepsilon n^2$. Con $q\le2/\rho$ y una constante fija $K_\rho$ suficientemente grande, esto implica $b<r_*/4$. La cota inferior de la fila da entonces $a\ge r_*/2$. Extraemos los $a$ vecinos como bloque. Cada edición interna o cruzada da una terna defectuosa distinta que pasa por $u$, por lo que el coste es a lo sumo $\varepsilon n^2$. El mismo cálculo de grados que para $C_0$ controla el resto y los tamaños de los bloques positivos.

Usamos esos bloques como lados positivos del sistema $0i$. Para $u\in U$, dos de sus vecinos ausentes en bloques distintos dan un defecto $0ii$ o una arista ausente ya contada al editar $V$. Hay $O_\eta(\varepsilon n^2)$ pares de ese tipo. La mayor intersección con un bloque tiene tamaño $\Omega_\eta(n)$, pues hay a lo sumo $2/\rho$ bloques y la fila tiene tamaño $r_*\pm5\varepsilon n$. El producto del tamaño de esa intersección por el número de vecinos fuera de ella muestra que este último es $O_\eta(\varepsilon n)$. Asignamos $u$ al bloque del lado cero que corresponde a la mayor intersección. Adaptar su fila a ese bloque cuesta $O_\eta(\varepsilon n)$ pares. Un bloque $B\subset V$ con bloque correspondiente $U_B$ contribuye ahora $|B|\bigl||U_B|-r_*\bigr|$ a la desviación de grados de $V$ hacia $U$. La desviación total es $O_\eta(\varepsilon n^2)$, así que $|U_B|=r_*+O_\eta(\varepsilon n)$. Aplicamos la construcción a cada color positivo.

**Los tres colores positivos.** En las clases residuales actuales $A',B',C'$ elegimos, cuando sea posible, $x\in A'$ con al menos $r_*/2$ vecinos ausentes en cada una de $B',C'$. Sean $S,T$ esas vecindades. Completar el par $S\times T$ en el grafo de aristas ausentes y suprimir las aristas ausentes cruzadas cuesta a lo sumo $\varepsilon n^2$, por los defectos $123$ que pasan por $x$. Para otro $y\in A'$, sean $a_y,b_y$ las fracciones de $S,T$ adyacentes a $y$ en el grafo de aristas ausentes. Un par de $S,T$ con exactamente una arista ausente hacia $y$ da un defecto, salvo que su propia arista no pertenezca al grafo de aristas ausentes. De aquí se obtiene

$$
a_y(1-b_y)+b_y(1-a_y)\le \frac{2\varepsilon n^2}{|S||T|}.
\tag{17}
$$

Si el lado derecho es $\lambda<1/4$ y $a_y\le1/2$, entonces $b_y\le2\lambda$ y $a_y\le2\lambda$. Si $a_y>1/2$, aplicamos el mismo argumento a las fracciones complementarias. Sean $A_*$ los vértices de este último caso. Para $y\in A_*$, emparejamos cada vecino ausente fuera de $S$ con cada uno de sus al menos $r_*/4$ vecinos ausentes en $T$. Cada par da un defecto en $y$ o una arista ausente cruzada contada en el pivote. Así, $y$ tiene $O_\eta(\varepsilon n)$ vecinos de ese tipo fuera de $S$. Lo mismo ocurre para $T$. Junto con (17), esto da el coste $O_\eta(\varepsilon n^2)$ de extraer $A_*,S,T$.

En cualquier etapa, el número de aristas ausentes originales entre lados extraídos y lados residuales es $O_\eta(\varepsilon n^2)$, pues se han usado a lo sumo $2/\rho$ pivotes. A lo sumo $O_\eta(\varepsilon n)$ vértices de una clase residual pueden haber perdido $r_*/4$ vecinos en alguna de las otras dos clases. La cota inferior de fila proporciona otro pivote salvo que $|A'|=O_\eta(\varepsilon n)$. Al terminar, la cota de grado hacia $A'$ y la de aristas cruzadas hacia la parte extraída de $A$ dan $|B'|+|C'|=O_\eta(\varepsilon n)$. Antes de cada extracción, el grado total de aristas ausentes de los vértices de $S$ hacia $A'$ es al menos $|S|(r_*-5\varepsilon n)$ menos la pérdida cruzada anterior. Por (17), todo salvo $O_\eta(\varepsilon n^2)$ de ese grado termina en $A_*$. Para $\varepsilon$ pequeño resulta $|A_*|\ge r_*/2$. Redistribuimos los vértices residuales con coste $O_\eta(\varepsilon n^2)$. Después, el grado de cada vértice hacia el lado opuesto es el tamaño del bloque correspondiente. Sumando las desviaciones sobre el bloque opuesto, de tamaño al menos $r_*/2$, obtenemos tamaños $r_*+O_\eta(\varepsilon n)$ en los tres lados.

### 3.4. Redondeo y sustitución de caras

Reincorporamos los vértices retirados provisionalmente asignándolos a clases y bloques. Esto cambia a lo sumo $O_\eta(\varepsilon n^2)$ pares. Cada partición construida está en una clase de color de tamaño $n/4+O_\eta(\varepsilon n)$ y consta de un número acotado de bloques de tamaño $r_*+O_\eta(\varepsilon n)$. Por tanto, tiene $n/D+O_\eta(\varepsilon)$ bloques. Para $\varepsilon$ suficientemente pequeño todos esos números son el mismo entero $t$. Esto demuestra (12).

Ponemos $r=\lfloor n/(4t)\rfloor$ y eliminamos $n-4tr<4t$ vértices. Reequilibramos las clases de colores a tamaño $tr$ y luego cada sistema a tamaño de bloque $r$. Las cotas de tamaño hacen que solo haya $O_\eta(\varepsilon n)$ reasignaciones. En el sistema $0i$ reequilibramos el lado positivo junto con su partición interna. Así se conservan las particiones compartidas de la Tabla 2. Cada reasignación afecta a lo sumo $n$ pares en un sistema, y el número de sistemas es fijo. Como $s$ es un entero positivo, el coste $O_\eta(n)$ de restringir al conjunto redondeado queda absorbido por $O_\eta(\varepsilon n^2)$.

Para pasar de ediciones de pares a ediciones de caras registramos la coloración antes y después del redondeo. En la coloración original, (15) da $O(sn^2)$ triángulos prohibidos del grafo de suma de colores no nula. Cada arista editada afecta a lo sumo $n-2$ ternas y cada vértice recoloreado afecta a lo sumo $\binom{n-1}{2}$ ternas. Esto da la cota de edición de caras.

Si $s=0$, los lados derechos de (15) y (16) son cero. El grafo interno de aristas ausentes de $C_0$ es una unión de cliques porque carece de caminos inducidos de longitud dos. Para $0i$, la vecindad ausente de un vértice de color cero en $C_i$ es una clique en el grafo de aristas ausentes y carece de aristas ausentes hacia su complemento en $C_i$. Ambas propiedades se deducen de prohibir exactamente dos aristas ausentes en una terna $0ii$. Todas las filas tienen tamaño $r_*$ y cada vértice positivo pertenece a una de ellas. Estas filas son, por tanto, exactamente los bloques internos positivos y sus bloques correspondientes de color cero. En el tipo $123$, dos aristas cruzadas ausentes fuerzan la tercera. Así, un par ausente entre $C_2$ y $C_3$ tiene vecindades ausentes iguales en $C_1$. Recíprocamente, la igualdad de esas vecindades no vacías obliga a que el par sea ausente. Los bloques tripartitos emparejados tienen lados de tamaño $r_*$ por los grados de las filas. La discrepancia nula de caras en (15) da el soporte completo de Lee sobre ese esqueleto. Se obtiene el modelo de igualdad sobre todos los vértices. $\square$

## 4. Descomposición con al menos cinco bloques

Las particiones de la Tabla 2 pueden tener intersecciones arbitrarias. El criterio siguiente es uniforme respecto de esas intersecciones.

**Teorema 4.1.** Para cada $t\ge5$ fijo existe $r_0(t)$ tal que, para $r\ge r_0(t)$, todo miembro de $\mathcal L(t,r)$ admite una descomposición si y solo si

$$
3\mid r^2t(t-1).
\tag{18}
$$

**Demostración.** Pongamos $m=tr$ y $b=m(m-r)/2$. Cada color tiene $b$ aristas internas y entre colores distintos hay $2b$ aristas. Cada grado es $4(m-r)$ y el número total de aristas es $16b=8r^2t(t-1)$. Esto da la necesidad. Para la suficiencia verificamos las hipótesis reticulares, fraccionales y geométricas del Teorema T del artículo III [6].

**El retículo.** Sea $\Gamma$ un grupo abeliano y sea $w:E\to\Gamma$ una función con suma cero en cada cara permitida. Fijamos dos vértices $x,y$ del mismo color. Para cualesquiera vecinos comunes $u,v$, elegimos un color $j$ de modo que se permitan las ternas de colores formadas por los colores de $x,u,j$ y de $x,v,j$. Se excluyen a lo sumo dos colores. Hay al menos $m-4r>0$ vértices $z$ de color $j$ adyacentes a $x,y,u,v$. Restamos las ecuaciones de los triángulos permitidos $xuz,yuz$ y luego las de $xvz,yvz$. Esto da

$$
w(xu)-w(yu)=w(xv)-w(yv)=-\bigl(w(xz)-w(yz)\bigr).
$$

La diferencia es constante en la vecindad común y tiene orden a lo sumo dos. Fijamos un vértice de referencia de cada color. Las diferencias respecto de esos vértices dan términos $p_x$ con $2p_x=0$. Para comprobar que son compatibles para cualquier par del mismo color, evaluamos las diferencias del par y de su vértice de referencia en un vecino común de los tres. Al restar $p_x+p_u$ de cada peso $w(xu)$, el peso resultante es invariante al sustituir cualquiera de los extremos por otro del mismo color, siempre que la arista esté presente. Para dos aristas del mismo tipo de color, unimos sus primeros extremos a un vecino común del segundo color y aplicamos la invariancia dos veces. Así, el peso ajustado es un valor $\lambda_{ij}$ por tipo de color. Los términos de vértice suman cero sobre las aristas porque todos los grados son pares. También suman cero en cada triángulo.

Escribimos $a=\lambda_{00}$, $b_i=\lambda_{0i}$, $c_i=\lambda_{ii}$ y $d_{ij}=\lambda_{ij}$ para colores positivos distintos. Todas las ternas permitidas de colores se realizan mediante elecciones sucesivas de vecinos comunes. Los tipos $00i,0ij,iii,iij$ dan

$$
2b_i=-a,\quad d_{ij}=-b_i-b_j,\quad 3c_i=0,\quad c_i+2d_{ij}=0.
$$

Las dos primeras identidades dan $2d_{ij}=2a$. La cuarta da $c_i=-2a$ y la tercera, $6a=0$. Para sumar sobre las aristas usamos $\sum_{i<j}d_{ij}=-2\sum_i b_i$ y $2\sum_i b_i=-3a$. El peso ajustado total es

$$
b\left(a+\sum_i c_i+2\sum_i b_i+2\sum_{i<j}d_{ij}\right)=4ba.
$$

Por (18), $3\mid b$. Así, $4ba$ es un múltiplo de $6a$ y se anula. Aplicamos el cálculo con $\Gamma=\mathbb Z^E/L$ y $w(e)$ igual a la clase del vector unitario de la arista. Esto da $\mathbf 1_E\in L$.

**Los pesos fraccionales.** Fijamos una terna ordenada de colores permitida y tomamos tres copias disjuntas de las clases, una por posición. Cada posición tiene dos particiones en $t$ bloques de tamaño $r$ que describen las aristas ausentes hacia las otras posiciones. Un vértice corresponde a una arista entre sus dos índices de bloque. El multigrafo bipartito resultante es $r$-regular y por el teorema de Hall se descompone en $r$ emparejamientos perfectos. Cada emparejamiento da una capa que corta una vez cada bloque de ambas particiones. Elegir una capa por posición da un grafo tripartito con $t$ vértices por parte y un emparejamiento perfecto ausente por par de partes.

Con cinco vértices por posición, reetiquetamos las tres partes para que dos emparejamientos ausentes sean la identidad. El tercero queda clasificado por el tipo de ciclos de una permutación de cinco elementos. Para cada uno de los siete tipos, un certificado finito exacto da descomposiciones cuya unión contiene todos los triángulos permitidos del grafo de capas correspondiente. El certificado usa 44 descomposiciones y cubre 443 triángulos representantes. Basta comprobar que cada terna listada pertenece al grafo, que los triángulos de cada lista particionan sus aristas y que todo triángulo permitido aparece en alguna lista. El promedio sobre las listas da pesos estrictamente positivos de carga unitaria en las capas de cinco vértices.

Para $t\ge5$, elegimos cinco vértices en cada posición de manera uniforme e independiente y extendemos uniformemente cada emparejamiento ausente restringido a uno perfecto entre los dos conjuntos elegidos. En cada resultado, el caso de cinco vértices da una descomposición fraccional de los grafos bipartitos restantes. Una arista presente dada sobrevive con probabilidad $20/[t(t-1)]$, porque las aristas presentes de su par de posiciones son equivalentes bajo reetiquetado simultáneo y cada par muestreado conserva 20 aristas. Dividimos la carga esperada por esa probabilidad para obtener carga unitaria. Cada triángulo permitido tiene peso positivo. Para un triángulo específico $xyz$, podemos incluir en los conjuntos elegidos a $x,y,z$, al compañero ausente de $x$ en la segunda y tercera posiciones, y al compañero ausente de $y$ en la tercera. Entonces el triángulo sobrevive a cada extensión de los emparejamientos. A $t$ fijo hay finitos grafos de capas, de modo que los pesos resultantes pertenecen a $[a_t,1]$ para algún $a_t>0$.

Levantamos los pesos de las capas con factor $1/r$. Cada arista fija entre posiciones ve las $r$ capas de la tercera posición, así que su carga es uno. En una cara del grafo sin orden, sumamos los seis pesos ordenados y dividimos por 18. Para una arista fija del grafo hay tres opciones de posición libre y dos órdenes para sus extremos. Cada una de esas seis colocaciones deja tres colores permitidos para completar, pues exactamente un color completa a cero. Antes de dividir, cada una de las dieciocho opciones aporta carga uno. La carga de la arista es $18/18=1$. Los pesos son de orden $1/r$, equivalentemente $1/n$ a $t$ fijo.

**Intercambios locales.** Todo par de vértices tiene al menos $m-2r$ vecinos comunes de cada color. Dadas dos caras permitidas $uva,uvb$ sobre la misma arista, elegimos $x$ del color de $u$ adyacente a $v,a,b$ y luego $y$ del color de $v$ adyacente a $u,a,b,x$. Evitamos las cuatro raíces y los vértices ya elegidos. Hay al menos $m-3r-4$ opciones para $x$ y $m-4r-5$ para $y$. El octaedro de pares opuestos $(u,x),(v,y),(a,b)$ tiene dos descomposiciones por paridad en cuatro triángulos transversales. Todos son permitidos. Al retirar $uva$ de su clase de paridad y $uvb$ de la otra, quedan las mismas siete aristas del núcleo, junto con una de las cuñas raíz $\{ub,vb\}$ y $\{ua,va\}$, respectivamente. Esto da una bisagra de seis vértices en la terminología de [6]. En el núcleo, $x$ e $y$ se recuperan como los únicos vecinos de $v$ y $u$, respectivamente. Las elecciones dan, por tanto, un número cuadrático de bisagras distintas.

Las cuatro cotas son uniformes a $t$ fijo. El Teorema T de [6] da la descomposición para $r$ suficientemente grande. $\square$

En la igualdad, la expresión de (8) es $(125+387/t)/137$. En particular, el Teorema 4.1 cubre los modelos con $5\le t\le32$, para los cuales (8) no proporciona holgura positiva fija.

## 5. Un criterio entero para alineaciones arbitrarias de los bloques

### 5.1. Celdas de intersección y certificado

En $C_0$ registramos la etiqueta del bloque interno y las tres etiquetas de sus bloques correspondientes del lado cero. En cada color positivo registramos la etiqueta del bloque interno y la del sistema tripartito positivo. Los vértices con el mismo registro forman una celda independiente. Entre dos celdas distintas, el par es completo o vacío, y en tres celdas distintas la condición de que un triángulo esté permitido es constante. Las cuatro etiquetas de $C_0$ dan a lo sumo $t^4$ celdas. Las dos etiquetas de cada una de las tres clases positivas dan a lo sumo $t^2$ celdas por clase. Hay, pues, a lo sumo $t^4+3t^2$ celdas originales, incluidas las vacías. La Figura 1 muestra las dos etiquetas de una clase positiva.

![Figura 1. Dos particiones en bloques de una clase positiva. Cada fila es un bloque interno que también usa el sistema con el color cero. Cada columna es un bloque del sistema de los tres colores positivos. La celda resaltada tiene registro (2, 3). En este ejemplo hay un vértice por celda.](figures/intersection-cells-es.png)

Usamos un enunciado general para un agrandamiento de una plantilla sin lazos con a lo sumo $K$ celdas. Sean $X_x$ una celda, $m_x=|X_x|$ y $T$ una terna permitida de celdas distintas, sin orden. Podemos empezar dividiendo un número acotado de celdas pequeñas en vértices individuales identificados. La adyacencia de la plantilla y las caras permitidas se heredan. El número de celdas originales y de vértices identificados acota la dimensión de los datos siguientes.

**Teorema 5.1 (certificado entero agrupado).** Fijemos $K$. Existe un umbral de orden que depende solo de $K$ tal que, en todo agrandamiento de al menos ese orden, el certificado siguiente equivale a una descomposición en triángulos permitidos. Para cada complejo anfitrión fijamos un refinamiento que separa un número acotado de vértices en celdas unitarias identificadas. Una vez fijado ese refinamiento, el certificado usa un intervalo vacío $[b,b')$ de una lista finita. Las cotas de anchura y las listas de intervalos son uniformes al fijar las cotas del número de celdas originales y de vértices identificados. El certificado consta de los siguientes datos.

1. Conteos enteros no negativos $p_T$, cada uno menor que $b$ o al menos $b'$. Un diagrama de triángulos disjuntos en aristas realiza exactamente los conteos inferiores a $b$.
2. Una fila entera no negativa $(d_{u,T})_{T\ni x}$ para cada vértice identificado y cada vértice del diagrama en $X_x$. Para los restantes vértices basta especificar la multiplicidad de cada fila usada en $X_x$. En cada coordenada, la fila dista a lo sumo $W$ de su media $p_T/m_x$, donde $W$ depende solo de los parámetros acotados y de $b$. Sus coordenadas de tipos con conteo inferior a $b$ son exactamente sus incidencias en el diagrama.
3. Cada fila especificada y sus totales, contados con multiplicidad, satisfacen

$$
\begin{aligned}
\sum_{T\supset xy} d_{u,T}&=m_y &&(u\in X_x,\ xy\text{ presente}),\\
\sum_{u\in X_x} d_{u,T}&=p_T &&(x\in T).
\end{aligned}
\tag{19}
$$

El diagrama usa menos de $bq$ triángulos si $q$ acota el número de coordenadas de tipo y hay alguna coordenada presente. En cualquier caso, su tamaño es a lo sumo $bq$. Hay a lo sumo $H+3bq$ filas especificadas de forma individual si se identifican a lo sumo $H$ vértices. Fijado el vector de conteos, una celda usa a lo sumo $(2W+1)^q$ filas distintas, pues cada coordenada entera pertenece a un intervalo de longitud $2W$.

**Corolario 5.2.** Para todo orden suficientemente grande, un miembro de $\mathcal L(t,r)$ con $t=3$ o $t=4$ admite una descomposición si y solo si tiene un certificado en el refinamiento que proporciona el Teorema 5.1. Las plantillas originales tienen a lo sumo 108 y 304 celdas, respectivamente. Los umbrales de orden son uniformes respecto de todas las alineaciones y tamaños de las intersecciones.

**Demostración del Corolario 5.2.** Tomamos las celdas de intersección descritas y aplicamos el Teorema 5.1 con $K=t^4+3t^2$. Los tamaños positivos pueden variar con $r$ y ser sublineales en el orden. El Teorema 5.1 depende solo de $K$. $\square$

### 5.2. Filas acotadas a partir de una descomposición

Dada una descomposición, registramos sus conteos y sus triángulos de tipos de conteo pequeño. Hay a lo sumo $q$ conteos positivos, así que al menos uno de $q+1$ intervalos disjuntos prescritos no contiene ninguno. En cada celda congelamos las coordenadas de conteo pequeño y los totales de columna. Dos filas difieren en un vector entero del núcleo de la aplicación lineal fija que toma las sumas de la primera línea de (19).

En un ortante ordenamos los vectores por los valores absolutos de sus coordenadas. Cada ortante contiene finitos vectores mínimos no nulos del núcleo, como se ve al seleccionar sucesivamente subsucesiones en cada coordenada entera no negativa. Todo vector del núcleo se descompone en una suma de vectores mínimos con los mismos signos coordenada a coordenada, pues al restar uno de ellos disminuye la suma de los valores absolutos. Sea $L_0$ una cota de las coordenadas de esos vectores mínimos para las finitas aplicaciones que permite el número de celdas.

Minimizamos la suma de cuadrados de las entradas de las filas con las coordenadas congeladas y los totales fijos. Cada triángulo del diagrama de conteo pequeño aporta una incidencia en cada uno de sus tres vértices. El diagrama tiene a lo sumo $bq$ triángulos, así que la suma de todas las entradas congeladas es a lo sumo $3bq$. La masa absoluta congelada de la diferencia de dos filas no excede la suma de sus entradas congeladas y queda también acotada por $3bq$. Una descomposición que conserva los signos suma las masas absolutas coordenada a coordenada. Cada sumando entero que toca una coordenada congelada aporta al menos uno a esa masa. Por tanto, a lo sumo $3bq$ sumandos pueden tocar alguna. Si una entrada difiere en más de $(3bq+1)L_0$ entre las dos filas, algún sumando $g$ que toca esa coordenada evita todas las congeladas. Transferimos $g$ de la primera fila a la segunda. Las filas siguen siendo no negativas, mantienen sus sumas en los enlaces y conservan sus totales combinados por tipo. Si $d$ es la diferencia original de las filas, el cambio de la función objetivo es

$$
-2\sum_j |g_j|(|d_j|-|g_j|)<0.
\tag{20}
$$

Esto contradice la minimalidad. En cada coordenada, la mayor y la menor entrada difieren, por tanto, en a lo sumo $(3bq+1)L_0$. La media de la columna queda entre ambas entradas y da la misma cota para la distancia de cada fila a la media. Agrupamos las filas iguales fuera del diagrama y de las celdas unitarias identificadas. Esto prueba la necesidad.

### 5.3. Realización del certificado en escalas crecientes

El Apéndice A describe el retículo residual y la completación densa en cada escala. El Apéndice B da las estimaciones de etiquetado de pares que se usan en la colocación.

**Elección de las escalas.** Hay a lo sumo $K$ celdas originales. Una lista finita de intervalos disjuntos de tamaños absolutos permite identificar las celdas por debajo de un intervalo vacío y dejar las demás por encima de su extremo superior. El extremo superior se elige una vez acotado el número de vértices identificados por debajo del extremo inferior, de modo que absorba todos los costes fijos de colocarlos. Ordenamos los tamaños restantes. En una lista fija de $K+1$ intervalos disjuntos y decrecientes para los cocientes, alguno no contiene ningún cociente entre tamaños consecutivos. Separamos en los cocientes inferiores a su extremo menor. En cada grupo $S_i$, los tamaños son comparables con cociente a lo sumo $\Lambda$. Entre grupos, la separación hace que cada grupo anterior sea pequeño respecto de cada celda posterior. Más precisamente, si $m_i=\min_{x\in S_i}m_x$, $M_i=\sum_{x\in S_i}m_x$ y $E_i$ es el número total de vértices anteriores e identificados, entonces

$$
 E_i\le\epsilon m_i,\qquad
 M_i\le\epsilon\min_{y\text{ posterior}} m_y .
\tag{21}
$$

La segunda desigualdad se usa solo si hay una celda posterior. Para cada extremo superior, la comparabilidad queda fijada antes de elegir el siguiente extremo inferior. Podemos por ello elegir $\epsilon$ después de fijar los errores permitidos de colocación para esa comparabilidad. El número acotado de intervalos da un umbral de orden único para toda la construcción.

**Colocación inicial.** Colocamos primero el diagrama. Para un tipo sin vértice identificado, sea $E$ el número de vértices anteriores a su primer grupo. Colocamos por adelantado los tipos ajenos al diagrama con $p_T<A(E+1)$, para una constante fija $A$. Por (21), su grado en cada vértice está acotado por $A+W$. El intercambio en tablas descrito abajo los coloca evitando el diagrama, si el extremo superior $b'$ del intervalo de conteos absolutos es suficientemente grande. Los tipos de conteo grande que pasan por un vértice identificado tienen exactamente uno, pues un par de vértices identificados puede pertenecer a un solo triángulo. Para cada raíz identificada y cada tipo, (19) da dos listas de la misma longitud $p_T$ en las otras dos celdas. Cada arista incidente con la raíz pertenece a una única lista porque su grado total en (19) es uno en el otro extremo. En el par opuesto, los grados de aristas no disponibles están acotados por la colocación inicial y por el número de vértices identificados ya procesados. Las listas tienen longitud al menos $b'$, así que el teorema de Hall permite completar las estrellas. Tras esta fase se ha cubierto toda arista incidente con un vértice identificado.

**Intercambio en tablas.** Para colocar un conteo $p$ en las celdas $a,b,c$, formamos primero una tabla de $p$ filas que respeta las multiplicidades de cada columna. Si un par de una fila no está disponible o se repite, buscamos una segunda fila con la cual intercambiar una coordenada. Escribimos $d_v=p/m_v+W$ y sea $\Delta_{u\to v}$ una cota del grado ya usado desde un vértice de la celda $u$ hacia la celda $v$. El número de opciones prohibidas al intercambiar la coordenada $a$ es a lo sumo

$$
 d_a+\sum_{v\in\{b,c\}}
 \bigl[d_a(\Delta_{v\to a}+d_v)+d_v(\Delta_{a\to v}+d_a)\bigr].
\tag{22}
$$

Para cada uno de los dos pares afectados, el primer término entre corchetes cuenta las opciones que dan al vértice fijo un vecino no disponible o repetido. El segundo cuenta la misma obstrucción en la otra fila. El $d_a$ inicial excluye las opciones que dejan la entrada igual. Si esta cota es inferior a $p$, un intercambio elimina un par defectuoso sin introducir otro. Equivalentemente, maximizamos el número de pares buenos, contando con multiplicidad uno cada par presente y disponible. El intercambio también funciona cuando fijamos un par en cada fila y solo se intercambia la coordenada restante.

Al inicio del grupo $S_i$, cada vértice anterior ha causado a lo sumo una pérdida por raíz superviviente hacia una celda restante dada, pues su par con esa raíz se cubrió una sola vez. El grado inicial no disponible entre celdas activas es a lo sumo $H_i=E_i+F$, con $F$ la pérdida fija de la colocación inicial. Al colocar los tipos por orden creciente de conteo, $\Delta_{u\to v}\le H_i+2q d_u$. En (22) dividido por $p$, los términos que pueden ser grandes tienen las formas

$$
 H_i/m_v,\qquad WH_i/p,\qquad
 p/(m_um_v),\qquad W/m_v,\qquad W^2/p.
\tag{23}
$$

En los tipos que no se colocaron por adelantado, $WH_i/p\le W/A+WF/b'$. Estas estimaciones explican el corte de conteo de la fase inicial.

**Un grupo.** Ponemos $R_i=B(H_i+W+1)$ con $B$ fijo. Elegimos un intervalo vacío de densidad interna con extremos consecutivos $\tau<\theta$ en los conteos normalizados por $m_i^2$. Los tipos internos de conteo al menos $\theta m_i^2$ son *tipos densos*. Los demás tipos internos son *tipos de baja densidad*. Reservamos los tipos densos y aplicamos el intercambio por orden de conteo a los internos de baja densidad y a los cruzados de conteo inferior a $R_i m_{\min}$, donde $m_{\min}$ es el menor de los tres tamaños de celda. Los términos de densidad de (23) son a lo sumo $\tau$ para los internos de baja densidad y a lo sumo $R_i/m_i$ para los demás. Este último es pequeño por (21) y el tamaño mínimo del grupo. Las colocaciones restantes dependen del número de celdas actuales del tipo, como muestra la Figura 2.

![Figura 2. Tipos que quedan en una escala. Con tres celdas actuales se completan las reservas dentro del grupo. Con dos celdas actuales se fija el par actual etiquetado. Con una celda actual se emparejan dos listas de extremos posteriores en cada raíz.](figures/scale-placements-es.png)

Para los tipos restantes que tocan dos celdas actuales, etiquetamos los pares disponibles entre ellas con el tipo de la cara que los cubrirá. En cada par de celdas usado por un tipo denso interno añadimos una etiqueta para reservar las aristas que requieren todos sus tipos densos. Una etiqueta prescribe los grados de ambos lados mediante (19), con anchura a lo sumo $qW$. Los huecos residuales provienen de grupos anteriores y de las colocaciones de conteo bajo, de modo que sus grados máximos relativos son pequeños. Cada etiqueta cruzada tiene conteo al menos $R_i$ veces el tamaño de la celda menor. Esta es la cota inferior que se usa en el intercambio para etiquetas escasas del Apéndice B. La reserva tiene densidad al menos $\theta/\Lambda^2$. La construcción para etiquetas abundantes de ese apéndice da sus estimaciones de vecinos comunes. Para cada tipo restante con dos celdas actuales usamos el par etiquetado como columnas fijas de una tabla e intercambiamos la coordenada posterior. Los pares afectados unen una celda actual con una posterior. La densidad relativa a través de cualquiera de ellos es a lo sumo $M_i/m_a\le\epsilon$ cuando $a$ es la celda posterior, de modo que (22) se aplica de nuevo.

Etiquetamos los pares restantes entre celdas actuales y posteriores para los tipos con una celda actual. Una celda actual $x$ de tamaño $m$ dispone de a lo sumo $mM_i$ pares hacia otros vértices actuales para los tipos con dos celdas actuales recién colocados. El grado que esos tipos consumen hacia una celda posterior de tamaño $N$ es a lo sumo $M_i+qW$ del lado de $x$ y a lo sumo $mM_i/N+qW$ del lado posterior. Esto da los huecos relativos pequeños que requiere la versión rectangular del lema de etiquetado. Cada etiqueta cruzada restante tiene conteo al menos $R_i m$. Las etiquetas dan listas de igual longitud en cada raíz actual. Para un tipo enraizado en $x$ con $P=p/m$, emparejamos sus listas por el teorema de Hall. Antes de estos emparejamientos el grado prohibido entre dos celdas posteriores es a lo sumo $H_i+q(\epsilon R_i+W)$. La colocación de listas anteriores en orden de conteo añade a lo sumo $q(\epsilon P+W)$. Para $P\ge R_i$, con $B$ suficientemente grande y luego $\epsilon$ suficientemente pequeño, el doble de la suma de ambas cantidades es inferior a $P-W$. Las listas se pueden emparejar exactamente como se asignaron.

Las aristas pendientes dentro de $S_i$ son ahora las reservas. Sus conteos por pares y sus grados locales son exactamente las sumas de los conteos y filas de tipos densos. Cada celda del soporte tiene tamaño al menos $M_i/(K\Lambda)$, cada conteo denso es al menos $\theta M_i^2/(K\Lambda)^2$ y cada par del soporte tiene densidad al menos $\theta/\Lambda^2$. El Apéndice A completa las reservas. Si no hay soporte de tipos densos, no queda ninguna arista residual dentro del grupo. Ya se cubrieron todas las aristas que tocan sus vértices. Los grados dirigidos residuales de los vértices posteriores son las sumas de sus registros sin usar y la pérdida en los pares posteriores aumenta a lo sumo $M_i$ por raíz. Así se recuperan las cotas de la inducción. El último grupo carece de cruces y se completa con el mismo argumento de tipos de baja densidad y reservas.

Para cada extremo superior $\theta$, el lema de completación densa fija una precisión. Elegimos los siguientes umbrales de separación entre etiquetas y de conteos bajos de modo que las pérdidas satisfagan esa precisión y (22). Hay un número acotado de tipos y etiquetas. Elegimos $B$ de modo que domine las cotas fijas para etiquetas escasas. Luego elegimos la separación entre escalas y los tamaños mínimos de los grupos para que los términos de (23) entren en las tolerancias resultantes. Por último, elegimos los extremos superiores de los conteos absolutos de modo que cubran todos los costes de anchura fija y del diagrama inicial. Equivalentemente, para cada corte inferior absoluto fijamos su $W$, hacemos las elecciones finitas y tomamos el siguiente extremo de conteo por encima de sus requisitos. El más restrictivo de los finitos umbrales de orden y de cociente da la uniformidad. Esto prueba la suficiencia y el Teorema 5.1. $\square$

### 5.4. Obstrucciones con tres y cuatro bloques

Un ejemplo con tres bloques tiene una obstrucción aun cuando los pesos fraccionales son positivos. Tomamos vértices base $(i,x)$ con $i\in\{0,1,2,3\}$ y $x\in\mathbb Z_3$. Dentro de un color o cuando interviene el color cero, eliminamos los pares de igual índice. Para cada par consecutivo de colores positivos en el ciclo $1,2,3,1$, eliminamos los pares cuya diferencia de índices en el sentido del ciclo es uno. Sustituimos cada vértice base por $r$ copias.

Las clases de aristas de la Tabla 3 distinguen los seis perfiles posibles de triángulos permitidos.

| Clase | Tipo de arista | Conteo base | Carga módulo ocho |
|:--|:--|--:|--:|
| $A$ | Interna al color cero | 3 | 2 |
| $B$ | Interna a un color positivo | 9 | 0 |
| $C$ | De cero a positivo, diferencia de índices $+1$ | 9 | 1 |
| $D$ | De cero a positivo, diferencia de índices $-1$ | 9 | 5 |
| $E$ | A lo largo del ciclo positivo, diferencia de índices $0$ | 9 | 6 |
| $F$ | A lo largo del ciclo positivo, diferencia de índices $-1$ | 9 | 2 |

*Tabla 3. Clases de aristas del ejemplo cíclico de tres bloques.*

Los perfiles $ACD,BBB,BEF,CCE,CDF,DDE$ tienen cargas $8,0,8,8,8,16$, respectivamente. Sus pesos base $1/3,1/3,1/3,1/6,1/3,1/6$ dan carga unitaria en cada arista base. Al dividir por $r$ los pesos de los triángulos levantados se obtiene carga unitaria en el agrandamiento. Cada vértice tiene grado $8r$ y el grafo tiene $48r^2$ aristas. Multiplicamos los conteos base de la Tabla 3 por sus cargas y sumamos para obtener $3\cdot2+9(1+5+6+2)=132$. Cada arista base se levanta a $r^2$ aristas. La carga es, pues, $132r^2\equiv4r^2\pmod8$. Toda suma con signo de triángulos permitidos tiene carga cero. Por tanto, una cubierta con signos es imposible para $r$ impar. Un certificado exacto para $r=2$ cubre sus 192 aristas con 64 triángulos permitidos. Sustituir cada vértice de ese diseño por $s$ copias y usar el cuadrado latino aditivo sobre $\mathbb Z_s$ en cada triángulo da una descomposición para todo $r=2s$.

Con cuatro bloques pueden faltar pesos positivos en todos los triángulos permitidos por otro motivo. Supongamos que todos los sistemas de bloques respetan una misma división en dos mitades, con dos bloques de cada color en cada lado. Cada vértice tiene $4r$ vecinos en su propia mitad y $8r$ en la otra. Damos peso dos a cada arista interna a una mitad y menos uno a cada arista cruzada. El peso total de las aristas es cero y el de un triángulo contenido en una mitad es seis. Un triángulo cruzado tiene peso cero. Toda descomposición entera o fraccional asigna, pues, peso cero a los triángulos contenidos en una mitad. El certificado del Teorema 5.1 permite conteos cero y comprueba el retículo residual y las ecuaciones de enlace exactamente sobre los tipos usados.

## 6. Transferencia de holgura tras una reparación local

La distancia de edición del Teorema 3.1 se controla en promedio sobre el conjunto de vértices. Para descomponer después de editar hace falta control local. Por ejemplo, tomemos $V=\mathbb F_2^q\setminus\{0\}$ y el sistema de ternas de Steiner con caras $\{x,y,x+y\}$. Identificamos los siete vectores no nulos de un subespacio de dimensión tres por sus etiquetas binarias $1,\dots,7$. Partimos de la familia completa de caras. En la arista $13$ dejamos solo $123$ y en la arista $24$ dejamos solo $124$. Las aristas son disjuntas, así que ninguna terna contiene ambas. En cada una se pierden $n-3$ caras, para un total de $2(n-3)$ supresiones. Una descomposición tendría que usar $123$ y $124$, que cubren ambas la arista $12$.

El vector de unos aún pertenece al retículo de las caras supervivientes. Para obtener una cubierta con signos partimos del sistema de ternas original. Sumamos las transversales pares y restamos las impares del octaedro con pares opuestos $(1,6),(2,5),(4,7)$. Cada arista del octaedro tiene una completación de cada paridad. El cambio con signo cancela $246$ e introduce $124$ en la arista $24$. Conserva $123$ en la arista $13$, pues el octaedro evita el vértice $3$. La cubierta con signos resultante usa solo caras supervivientes. Así, la pertenencia al retículo y una cota lineal del total de ediciones de caras todavía permiten que dos aristas fuercen caras incompatibles. La construcción del suplemento formal [8] usa la cota superior $2n$ para el número de ediciones de caras.

El criterio siguiente carga la reparación a los vértices y las supresiones posteriores a los pares afectados. Para un conjunto $J$ de aristas, $\mathbf1_J$ también denota su vector sobre el esqueleto de referencia.

**Proposición 6.1 (completación tras una reparación fija).** Sea $(G_0,H_0)$ un complejo de índice dos que satisface (8) con $\sigma>0$ fijo y sea $\ell$ su carácter detector. Sea $(G,H)$ un complejo objetivo con divisibilidad ordinaria, sobre el mismo conjunto de vértices y de orden suficientemente grande. Un empaquetamiento $Q$ de caras de $H$ disjuntas en aristas cubre cada arista fuera de $G_0$. Se prescribe un empaquetamiento $P$ de caras de $H$ disjuntas en aristas en el esqueleto restante. Sea $F$ una familia de caras que se deben evitar, disjunta de $Q\cup P$, y escribamos $R=G-E(Q\cup P)$. Supongamos que el grado máximo de $E(G_0)\setminus E(R)$ es a lo sumo $\alpha\sigma n/4$. En cada arista común, supongamos que el número de completaciones de referencia perdidas que aún tienen soporte en el esqueleto común, más el número declarado que se debe evitar en esa arista, es a lo sumo $\beta\sigma n/4$. Entonces $Q\cup P$ se extiende a una descomposición que evita $F$ si y solo si

$$
\ell(\mathbf1_{E(R)})=0
\quad\text{o}\quad
\exists T\in H\setminus F
\text{ con soporte en }R\text{ y }\ell(\mathbf1_{E(T)})=2 .
\tag{24}
$$

**Demostración.** Verificamos la densidad en el esqueleto residual $R$. Conservamos las caras que pertenecen a $H_0$ y a $H\setminus F$. El presupuesto de aristas incidentes aumenta el grado normalizado de la vecindad cerrada ausente en a lo sumo $\alpha\sigma/4$. En una arista superviviente, el presupuesto de caras aumenta el número normalizado de completaciones prohibidas entre vecinos comunes en a lo sumo $\beta\sigma/4$. Los dos cargos dejan holgura al menos $\sigma/2$. El residual objetivo incluye todas las caras permitidas fuera de $F$ y tiene al menos esa holgura.

Consideremos el retículo de la referencia retenida. Cada vector ordinario sobre $R$ se extiende por cero a uno sobre $G_0$. El carácter toma, pues, valores en $\{0,2\}$. Por el resultado de restricción del artículo A [4, Proposición 8.3], el retículo permitido de la referencia retenida es el núcleo del carácter sobre los vectores ordinarios de $R$. Eliminar empaquetamientos de triángulos conserva la divisibilidad ordinaria, así que $\mathbf1_{E(R)}$ es uno de esos vectores. Si su valor es cero, usamos solo las caras de referencia retenidas. Si vale dos y hay una cara como en (24), añadir esa cara genera la otra clase lateral del núcleo. El artículo A aplicado a la referencia retenida y ampliada da una descomposición. Esta usa la cara añadida, pues una descomposición formada solo por caras de referencia retenidas tendría carga cero. Por último, si el valor es dos y no hay tal cara, cada columna permitida superviviente tiene carga cero. Su suma no puede ser el vector residual. $\square$

**Corolario 6.2 (construcción de la reparación).** Sea $J=G\cap G_0$ el esqueleto común. Fijemos $0<\kappa\le1$ y $\varepsilon=\min(\kappa,\alpha\sigma)/100$. Supongamos que los grados máximos de $E(G)\setminus E(G_0)$ y de $E(G_0)\setminus E(G)$ son ambos a lo sumo $\varepsilon^2 n$. En cada arista común permitimos a lo sumo $\beta\sigma n/4$ caras de referencia perdidas con soporte en $J$. Supongamos que cada arista nueva $uv$ tiene al menos $\kappa n$ completaciones permitidas con las dos aristas laterales en $J$. Para $n$ suficientemente grande existe una reparación $Q$ a la cual se aplica la Proposición 6.1 con $P=F=\varnothing$.

**Demostración.** Cubrimos las aristas nuevas en cualquier orden. Un vértice queda indisponible como auxiliar después de servir $h=\lfloor\varepsilon n\rfloor$ veces. Hay a lo sumo $\varepsilon^2n^2/2$ aristas nuevas. Cada triángulo colocado usa un vértice auxiliar y cada vértice que alcanzó el límite usó al menos $h\ge\varepsilon n/2$ de las colocaciones para $n$ suficientemente grande. Por tanto, a lo sumo $\varepsilon n$ vértices alcanzan el límite. Cada vértice tiene a lo sumo $\varepsilon^2n+2h$ aristas comunes ya usadas, pues un uso como extremo aporta una arista común y un uso auxiliar aporta dos. En $uv$ se excluyen, por tanto, a lo sumo $(5\varepsilon+2\varepsilon^2)n<\kappa n$ posibilidades. Podemos elegir una completación y continuar. La reparación tiene grado máximo usado a lo sumo $2\varepsilon^2n+2h$. Al incluir las aristas de referencia suprimidas, el total es a lo sumo $(3\varepsilon^2+2\varepsilon)n\le\alpha\sigma n/4$. El presupuesto restante de caras es el de las hipótesis. $\square$

Si una arista nueva tiene dos conjuntos de al menos $\kappa n$ candidatos cuyas cargas de las dos aristas laterales difieren en dos, la procesamos al final. Sobrevive un candidato de cada conjunto. Las dos elecciones dan vectores residuales con valores opuestos del carácter en $\{0,2\}$. La elección de valor cero se completa usando solo las caras de referencia retenidas.

## Apéndice A. Completación densa en una escala

Damos las partes reticular y fraccional de la completación usada en la sección 5. Trabajamos sobre una plantilla fija con a lo sumo $K$ celdas de tamaños $m_x\ge\eta_0 N$, donde $N$ es el orden del grupo. Sea $R$ el esqueleto reservado. Conservamos solo un conjunto fijo de tipos de triángulos a través de sus pares con soporte. Para un par $xy$ de ese soporte, sea $d_{xy}$ la densidad de $R$ en $X_x\times X_y$. Supongamos que $d_{xy}\ge\gamma>0$ y que para cada celda objetivo $z$ y a lo sumo ocho raíces distintas $U$ de celdas vecinas en la plantilla se cumple

$$
\left|\,\left|\bigcap_{u\in U}N_R(u)\cap X_z\right|
-m_z\prod_{u\in U}d_{x(u)z}\right|\le\zeta m_z .
\tag{25}
$$

Cada tipo seleccionado tiene conteo $p_T\ge\theta_0 N^2$. Los conteos suman los números de aristas de todos los pares. Las filas de vértices son números no negativos cuyas sumas dan los grados residuales hacia las celdas vecinas. En el argumento reticular son enteros.

**Retículo de la plantilla completa.** Fijamos una referencia $o_x$ en cada celda. En su retículo de vértices tomamos la base $e_{o_x}$ y $e_u-e_{o_x}$ para $u\ne o_x$. En cada par de celdas usamos el producto tensorial de las dos bases. El vector de incidencia de un triángulo sobre tres referencias tiene únicamente coordenadas de totales por par. Al sustituir una referencia por $u$ y restar el triángulo de referencias se cancela el par opuesto a $u$ y queda la columna del enlace sin signo en $u$. Con dos sustituciones, restamos los dos triángulos de sustitución simple y devolvemos el triángulo de referencias. Solo queda el par que contiene los dos vértices sustituidos, lo que da una sola coordenada de doble diferencia. Por cada par con soporte pasa un tipo seleccionado, de modo que todas las coordenadas de doble diferencia están disponibles. Recíprocamente, cada triángulo se desarrolla en estos tres tipos de coordenadas. El retículo entero es su suma directa. En particular, los conteos del cociente y las filas de vértices de la sección 5 se levantan al retículo sobre la plantilla completa.

**De triángulos virtuales a triángulos supervivientes.** Para cada arista física ausente $uv$ de un par con soporte, elegimos un triángulo virtual canónico $uvc$ de un tipo seleccionado cuyas dos aristas laterales estén en $R$. Por (25) hay al menos $aN$ opciones para una constante fija $a>0$. Para un triángulo virtual $uvw$ tomamos clones nuevos $u',v',w'$ en las mismas tres celdas, de modo que sobrevivan todos los pares consultados salvo los pares originales de las raíces. Escribimos $[uvw]$ para el vector de incidencia de una cara. En la plantilla completa,

$$
\begin{aligned}
{[uvw]}={}&[uv w']+[u v' w]+[u' v w]+[u'v'w']\\
        &-[u v'w']-[u' v w']-[u'v'w].
\end{aligned}
\tag{26}
$$

Cada una de las tres primeras caras tiene a lo sumo una arista ausente. Si en $uvw$ solo falta $uv$, lo sustituimos por su triángulo canónico $uvc$ mediante

$$
\begin{aligned}
{[uvw]}-[uvc]={}&[u v' w]+[u' v w]+[u'v' c]\\
             &-[u v' c]-[u' v c]-[u'v'w].
\end{aligned}
\tag{27}
$$

Los clones se unen a ambos terceros vértices y satisfacen las adyacencias necesarias con las raíces y entre clones. El número de consultas de vecinos comunes está acotado por (25). El lado derecho solo usa caras supervivientes de tipos seleccionados. En cualquier combinación con signos cuyo soporte esté en $R$, los coeficientes de las caras virtuales canónicas se cancelan, arista ausente por arista ausente. Esto prueba la transferencia reticular sin perder integralidad.

**Corrección real acotada.** En la plantilla completa, un vector real de aristas $f$ en el espacio generado por las caras tiene un levantamiento de norma a lo sumo $A\|f\|_\infty/N$, con $A$ dependiente solo de $K,\eta_0$. Para construirlo descomponemos cada matriz de un par en la media del bloque, las dos desviaciones de las medias de filas y columnas y un resto con sumas nulas por fila y columna. Los vectores de totales por par y de totales centrados por fila pertenecen a las imágenes de las matrices del cociente y de los enlaces sin signo, respectivamente. Usamos inversas derechas reales fijas en esas imágenes. Distribuimos uniformemente la solución de los totales por par sobre cada tipo con soporte, con denominador $m_xm_ym_z$. Distribuimos uniformemente la solución del total de fila en $u\in X_x$ sobre las otras dos celdas con denominador $m_ym_z$. Por linealidad, la suma de estas correcciones sobre $u\in X_x$ se anula en las aristas opuestas. Finalmente distribuimos el resto de cada matriz de un par en partes iguales sobre un tipo de completación seleccionado. Como las sumas de sus filas y columnas son cero, no altera las cargas de los otros pares. Cada término satisface la cota indicada porque las dimensiones del cociente y de los enlaces están acotadas y cada $m_x\ge\eta_0 N$.

Si $f$ tiene soporte en $R$, aplicamos (26)–(27) al levantamiento. Elegimos uniformemente entre al menos $aN$ posibilidades en las completaciones canónicas y en las elecciones sucesivas de clones, y tomamos las esperanzas de los coeficientes supervivientes. Para una cara de salida fija que hereda $j$ vértices originales, hay $O_K(N^{3-j})$ caras de entrada posibles, y los otros $3-j$ vértices tienen probabilidad condicional a lo sumo $(aN)^{-(3-j)}$ de tomar los valores especificados. En (26)–(27) hay un número acotado de posiciones. Por tanto, para cada cara de salida la suma de los coeficientes absolutos sobre las caras de entrada está acotada. Aplicar esta cota al levantamiento en la plantilla completa da norma a lo sumo $A'\|f\|_\infty/N$. Las elecciones canónicas compartidas conservan la cancelación. Para estimar la norma solo se usan las probabilidades marginales de una cara de entrada cada vez.

En una cara superviviente de tipo $T=xyz$, damos peso inicial

$$
\frac{p_T}{m_xm_ym_zd_{xy}d_{xz}d_{yz}}.
\tag{28}
$$

Para una arista superviviente fija de tipo $xy$, el número de completaciones supervivientes en $X_z$ difiere de $m_zd_{xz}d_{yz}$ en a lo sumo $\zeta m_z$. Como $\sum_{T\supset xy}p_T=m_xm_yd_{xy}$, (28) da carga de arista a distancia a lo sumo $\zeta/\gamma^2$ de uno. Los pesos iniciales están entre $\theta_0/N$ y $1/(\eta_0^3\gamma^3N)$. Por el cálculo entero anterior, el error de carga extendido por cero pertenece al espacio requerido generado por las caras. La norma de su corrección es a lo sumo $A'\zeta/(\gamma^2N)$, que no supera $\theta_0/(2N)$ para $\zeta$ pequeño. La descomposición fraccional corregida es positiva y difusa.

Finalmente, (25) da un número lineal de vecinos comunes de todo tipo de completación requerido. Para dos caras raíz que comparten una arista, proporciona los clones de la bisagra octaédrica de seis vértices de la sección 4. Cada clon tiene al menos $aN$ opciones después de una exclusión acotada. La transferencia reticular y los pesos corregidos dan las dos hipótesis restantes del artículo III [6, Teorema T]. El resultado es una descomposición exacta de la reserva para $N$ suficientemente grande.

## Apéndice B. Realización de etiquetas entre dos celdas

Sean $m\le N$ los tamaños de los lados de un par presente. Las etiquetas asignadas son tipos de triángulos y, si hace falta, una etiqueta de reserva. Una etiqueta de total $p$ prescribe grados en ambos lados a distancia a lo sumo $W_0$ de $p/m$ y $p/N$. En cada vértice los grados prescritos suman el grado disponible. Usamos las dos colocaciones siguientes.

**Etiquetas escasas.** Sean $D_X,D_Y$ los grados máximos de la etiqueta y $\Delta_X,\Delta_Y$ los grados no disponibles hacia el lado opuesto, incluidas las etiquetas ya colocadas. Partimos de un emparejamiento cualquiera de las dos listas de extremos. Si una arista está indisponible o repetida, buscamos una segunda arista con la cual intercambiar el segundo extremo. A lo sumo $D_X+D_Y$ opciones repiten un extremo. A lo sumo $D_Y(\Delta_X+D_X)$ dan un vecino indisponible o repetido en la primera raíz, y a lo sumo $D_X(\Delta_Y+D_Y)$ lo hacen en la segunda. La colocación es posible si

$$
p>D_Y(\Delta_X+D_X)+D_X(\Delta_Y+D_Y)+D_X+D_Y.
\tag{29}
$$

Cada intercambio reduce el número de apariciones indisponibles y de apariciones permitidas que exceden una por arista. Un intervalo de densidad separa las etiquetas escasas, cuyos cocientes $p/(mN)$ tienen cota superior suficientemente pequeña, de las abundantes, con cota inferior fija. Al dividir (29) por $p$, las contribuciones de la anchura y los huecos incluyen $W_0(\Delta_X+\Delta_Y)/p$. Para un par de celdas actuales de la sección 5, los huecos son $O(H_i+qR_i+q\tau m_i)$ en cada lado y $p\ge R_i m_i$. El cociente es pequeño tras elegir $B$ y el tamaño mínimo del grupo. Para un par de celda actual y posterior, las dos pérdidas adicionales causadas por tipos con dos celdas actuales son a lo sumo $M_i+qW$ y $mM_i/N+qW$, y $p\ge R_i m$. Su contribución es $O_{K,\Lambda}(W_0/R_i+W_0^2/p)$ porque $M_i\le K\Lambda m$. Los demás términos de (29) divididos por $p$ tienden a cero al disminuir los huecos relativos, la cota superior de densidad escasa o el recíproco del tamaño del lado menor. Colocamos las etiquetas escasas por orden creciente de conteo. Su contribución total a los huecos de las etiquetas abundantes queda acotada por la suma de sus densidades y las anchuras fijas divididas por el tamaño del lado menor.

**Etiquetas abundantes en un rectángulo.** Supongamos que cada etiqueta restante tiene densidad al menos $\gamma_0>0$ fija y que los huecos son una fracción pequeña en ambas orientaciones. Asignamos independientemente las etiquetas en cada columna de la matriz del par, de manera uniforme entre las asignaciones que realizan sus conteos prescritos. En una entrada superviviente, la probabilidad de una etiqueta difiere de la densidad objetivo de aristas en a lo sumo $O(W_0/m+\delta_0)$ cuando los huecos forman una fracción a lo sumo $\delta_0$. Un error de fila tiene entonces esperanza $O((W_0/m+\delta_0)N+W_0)$. La desigualdad de Hoeffding hace que todos los errores de fila sean a lo sumo $aN$ con probabilidad positiva, para cualquier $a>0$ fijo y pequeño, tomando $\delta_0$ pequeño y $m$ grande. El número de pruebas de fila es a lo sumo una constante por $N$.

Para cualquier patrón de etiquetas prescritas en a lo sumo $k$ filas distintas, donde $k$ acota el número de etiquetas, una fracción positiva de columnas contiene todas las filas. En cada una la probabilidad del patrón es al menos $(\gamma_0/2)^k$ para $m$ suficientemente grande. La desigualdad de Chernoff da un número lineal de columnas testigo simultáneamente para todos los patrones, cuyo número es polinómico en $N$. Formamos el multigrafo bipartito dirigido de discrepancias de filas, con un arco de superávit desde la etiqueta a su fila y un arco de déficit desde la fila a la etiqueta. Todos los grados se equilibran porque los tamaños de fila y los totales de columna son correctos. Un ciclo simple usa a lo sumo $k$ filas. Elegimos una columna testigo en que las etiquetas excedentes del ciclo sigan intactas y redistribuimos cíclicamente las entradas. Los conteos de columna se conservan y se elimina una unidad de discrepancia en cada fila participante. Cada fila cambia a lo sumo $kaN$ veces. Para $a$ suficientemente pequeño, las modificaciones anteriores no agotan las columnas testigo de ningún ciclo. Esto prueba la realización exacta de manera uniforme respecto del cociente de los tamaños.

**Conservación de vecindades comunes en celdas comparables.** Muestreamos independientemente por columnas como en la colocación rectangular. En una consulta a una celda objetivo del lado de las filas, las columnas vecinas fijas especifican subconjuntos de reserva uniformes e independientes de la celda objetivo. Los revelamos sucesivamente. En cada paso, el tamaño esperado de la intersección es el número actual de candidatos multiplicado por la fracción de reserva, salvo las entradas indisponibles de la columna. La concentración hipergeométrica da un error pequeño respecto del tamaño de la celda objetivo. Cuando la celda objetivo está del lado de las columnas, los vértices candidatos son independientes. La probabilidad de las etiquetas requeridas en una columna es un cociente de factoriales descendentes, pues la columna contiene los conteos exactos. Difiere del producto de las densidades correspondientes en $O_k(W_0/m+\delta_0+1/m)$. Las consultas que atraviesan ambas orientaciones combinan las estimaciones revelando primero las columnas fijas y luego comprobando las columnas candidatas independientes. Una cota de unión polinómica da una sola asignación que satisface (25) con cualquier precisión fija, junto con las cotas de discrepancia por fila y los testigos de los ciclos de columna.

Para conservar las estimaciones de vecinos comunes, contamos los cambios de cada lado. Si el error inicial por fila y etiqueta es a lo sumo $aN$, hay a lo sumo $kamN$ cambios en un par. Para imponer un límite de $\omega m$ por columna, a lo sumo $2kaN/\omega$ columnas han gastado ya $\omega m-k$ cambios. Las excluimos junto con las a lo sumo $k^2aN$ columnas modificadas en alguna fila del ciclo actual. Para $a$ suficientemente pequeño, ambas exclusiones dejan una columna testigo. El etiquetado final realiza los grados requeridos y cambia a lo sumo $\omega m$ entradas por columna y $kaN$ por fila. Una consulta de hasta ocho raíces cambia a lo sumo en la suma de los ocho presupuestos incidentes. Elegir con suficiente precisión el muestreo y con suficiente holgura los límites de cambio prueba (25) para las reservas. Las colocaciones posteriores usan solo etiquetas sin reserva y conservan estos recuentos de vecinos comunes.

El suplemento formal [8] obtiene las estimaciones de la reserva muestreando aristas de manera independiente y corrigiendo después los conteos de columnas y filas.

## Agradecimientos

El autor agradece profundamente a su esposa María Paz y a sus hijos Lucas, Juan Cristóbal, Francisca, Raimundo y Benjamín su cariño, paciencia y apoyo.

## Uso de inteligencia artificial y herramientas computacionales

Se utilizaron Claude, de Anthropic, y ChatGPT/Codex, de OpenAI, para explorar y comprobar argumentos y preparar el manuscrito.

El autor es responsable de los argumentos, las citas, el código y la presentación. Ningún sistema de IA figura como autor.

Lean y mathlib comprobaron las declaraciones enumeradas en el suplemento formal [8]. Comprobaciones finitas exactas verificaron los certificados de las capas y el ejemplo cíclico.

## Referencias

[1] H. Lee. *Toward a high-dimensional Dirac's theorem*. SIAM Journal on Discrete Mathematics 39 (2025), 657–680. [Artículo](https://doi.org/10.1137/24M1659509). [Preprint](https://arxiv.org/abs/2310.15909v2).

[2] M. Delcourt, T. Lesgourgues y L. Postle. *Triangle decompositions of two-dimensional simplicial complexes*. arXiv:2611.28360v1 (2026). <https://arxiv.org/abs/2611.28360v1>

[3] M. Zheng. *On the existence of Steiner triple systems in 3-uniform hypergraphs*. Tesis de maestría, Universidad de Hamburgo, 2024. <https://mx-xz.github.io/assets/pdfs/master_thesis_Michael_Zheng.pdf>

[4] J. P. Traverso Gianini. *Integral triangle decompositions in dense simplicial complexes*. Artículo A de la serie sobre descomposición en triángulos y enumeración combinatoria. Preprint 1.0 (2026). DOI <https://doi.org/10.5281/zenodo.24611003>. [Manuscrito de esta edición](https://github.com/jtraverso/dense-triangle-decompositions/blob/v1.0/preprints/INTEGRAL/01_manuscript/integral_es.pdf).

[5] J. P. Traverso Gianini. *Maximum-entropy enumeration of triangle decompositions in dense simplicial complexes*. Artículo B de la serie sobre descomposición en triángulos y enumeración combinatoria. Preprint 1.0 (2026). DOI <https://doi.org/10.5281/zenodo.24611007>. [Manuscrito de esta edición](https://github.com/jtraverso/dense-triangle-decompositions/blob/v1.0/preprints/ENTROPY/01_manuscript/entropy_es.pdf).

[6] J. P. Traverso Gianini. *Triangle decompositions III: Physical typed absorption and prescribed statistics*. Preprint 1.0 (2026). <https://aixiv.online/pdf/2611.00018>. Enunciado formal y código registrado en <https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-03-000012&version=1>.

[7] M. Zheng. *Codegree conditions for (fractional) Steiner triple systems*. SIAM Journal on Discrete Mathematics 40 (2026), 959–987. [Artículo](https://doi.org/10.1137/24M1711108). [Preprint](https://arxiv.org/abs/2411.07981v2).

[8] J. P. Traverso Gianini. *Suplemento en Lean de Umbral exacto de codegrado para los sistemas de ternas de Steiner y estabilidad de la obstrucción de Lee*. Artículo C de la serie sobre descomposición en triángulos y enumeración combinatoria. Preprint 1.0 (2026). <https://github.com/jtraverso/dense-triangle-decompositions/tree/paper-c-v1.0/preprints/RIGIDITY/05_formalization>.
