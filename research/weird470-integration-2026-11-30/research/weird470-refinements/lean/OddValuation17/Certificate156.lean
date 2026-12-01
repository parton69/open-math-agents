import OddValuation17.Certificate155

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1248 : Certificate := (P (P (P (P (S (State.search 3445 4536 139 3) chunk1247) (E (J 187 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 761 D) D)) D) D) D) D) (E (J 871 D) D)) (E (J 899 D) D)) D) D) (E (J 995 D) D)) D) (E (J 1075 D) D)) (E (J 1121 D) D)) D) (E (J 1229 D) D)) D) D) D) D) D) (E (J 1787 D) D)) D) D) D) D) D) (E (J 3635 D) D)) (E (J 4457 D) D)) D) (E (J 8355 D) D)) (E (J 15217 D) D)) D)) D)) D) D) (E (J 201 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 1021 D) D)) D) D) D) D) (E (J 1227 D) D)) (E (J 1281 D) D)) D) D) (E (J 1485 D) D)) D) (E (J 1671 D) D)) (E (J 1785 D) D)) D) (E (J 2077 D) D)) D) D) D) D) D) (E (J 4391 D) D)) D) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1248 : (State.search 3445 4536 131 3).Closed :=
  checkCertificate_sound cert_chunk1248 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1249 : Certificate := (P (P (P (P (P (P (P (S (State.search 65 84 67 4) chunk1224) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 3965 5208 97 3) chunk1233) D) D) D) (E (J 261 (P (P (P (P (P (P (P (P D (E (J 4649 D) D)) D) D) (E (J 7381 D) D)) (E (J 9245 D) D)) D) D) (E (J 42267 D) D))) D)) D) D) (E (J 331 D) D)) D) (E (J 413 D) D)) D) D) (E (J 719 D) D)) (E (J 993 D) D)) D) (E (J 5649 D) D))) (E (J 67 (P (P D (E (J 1347 D) D)) D)) D))) (E (J 67 (P (P (P (P (S (State.search 3835 5040 77 3) chunk1242) D) (E (J 1189 D) D)) (E (J 2177 D) D)) D)) (E (J 69 (P (P D (E (J 1793 D) D)) (E (J 5657 D) D))) D))) D) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 3445 4536 131 3) chunk1248) D) (E (J 211 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 1199 D) D)) D) D) (E (J 1349 D) D)) D) D) D) D) (E (J 1735 D) D)) (E (J 1845 D) D)) D) D) (E (J 2301 D) D)) D) (E (J 2777 D) D)) (E (J 3109 D) D)) D) (E (J 4115 D) D)) D) D) D) D) D)) D)) D) D) D) D) D) D) (E (J 265 (P (P D (E (J 25503 D) D)) D)) D)) D) (E (J 291 D) D)) (E (J 305 D) D)) D) (E (J 343 D) D)) (E (J 367 D) D)) D) (E (J 433 D) D)) D) D) D) (E (J 719 D) D)) D) D) (E (J 1711 D) D)) D)) (E (J 81 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1249 : (State.search 65 84 53 4).Closed :=
  checkCertificate_sound cert_chunk1249 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1250 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (P (P (P (P (P (P (P (P D (E (J 929 D) D)) D) (E (J 1003 D) D)) D) D) D) D) D) D)) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 1205 D) D)) (E (J 1263 D) D)) D) (E (J 1403 D) D)) D) D) D) D) D) (E (J 2181 D) D)) D) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 1283 D) D)) (E (J 1351 D) D)) D) (E (J 1511 D) D)) D) D) D) D) D) (E (J 2453 D) D)) D) D) D) D) D) (E (J 8109 D) D)) D)) D) (E (J 197 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 1335 D) D)) D) (E (J 1483 D) D)) (E (J 1573 D) D)) D) (E (J 1795 D) D)) D) D) D) D) D) (E (J 3299 D) D)) D) D) D) D) D) (E (J 53677 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1250 : (State.search 3055 4032 193 3).Closed :=
  checkCertificate_sound cert_chunk1250 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1251 : Certificate := (P (P (P (P (P (P (P (P (P (P (S (State.search 3055 4032 193 3) chunk1250) (E (J 199 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 1439 D) D)) D) (E (J 1613 D) D)) (E (J 1719 D) D)) D) (E (J 1987 D) D)) D) D) D) D) D) (E (J 4015 D) D)) D) D) D) D) D)) D)) D) D) D) D) (E (J 211 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 1945 D) D)) D) D) (E (J 2457 D) D)) D) (E (J 3009 D) D)) (E (J 3403 D) D)) D) (E (J 4647 D) D)) D) D) D) D) D)) D)) (E (J 215 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 2209 D) D)) D) D) (E (J 2895 D) D)) D) (E (J 3693 D) D)) (E (J 4301 D) D)) D) (E (J 6501 D) D)) D) D) D)) D)) D) D) (E (J 223 (P (P (P (P (P (P (P (P (P (P D D) (E (J 3393 D) D)) (E (J 3845 D) D)) D) D) (E (J 6545 D) D)) D) (E (J 12799 D) D)) (E (J 25109 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1251 : (State.search 3055 4032 173 3).Closed :=
  checkCertificate_sound cert_chunk1251 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1252 : Certificate := (P (P (P (P (P (S (State.search 65 84 53 4) chunk1249) D) D) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 3055 4032 173 3) chunk1251) D) D) (E (J 235 (P (P (P (P (P D D) D) (E (J 11339 D) D)) (E (J 18655 D) D)) D)) D)) D) (E (J 243 (P (P D D) D)) D)) D) D) (E (J 259 D) D)) D) D) (E (J 277 D) D)) (E (J 283 D) D)) D) D) D) D) (E (J 329 D) D)) (E (J 341 D) D)) D) D) (E (J 383 D) D)) D) (E (J 423 D) D)) D) D) D) D) D) D) (E (J 719 D) D)) D) (E (J 937 D) D)) (E (J 1113 D) D)) D) (E (J 1859 D) D)) (E (J 2881 D) D)) D)) (E (J 101 D) D))) D) (E (J 119 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 263 D) D)) D) D) D) D) D) (E (J 281 D) D)) D) D) D) D) D) (E (J 307 D) D)) (E (J 311 D) D)) D) (E (J 321 D) D)) (E (J 327 D) D)) D) D) D) D) (E (J 361 D) D)) (E (J 369 D) D)) D) D) (E (J 399 D) D)) D) D) (E (J 435 D) D)) D) (E (J 465 D) D)) D) D) (E (J 521 D) D)) D) D) (E (J 601 D) D)) (E (J 633 D) D)) D) D) D) D) (E (J 913 D) D)) (E (J 1009 D) D)) D) D) (E (J 1517 D) D)) D) (E (J 2381 D) D)) D) D) D)) (E (J 127 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1252 : (State.search 65 84 43 4).Closed :=
  checkCertificate_sound cert_chunk1252 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1253 : Certificate := (P (P (P (S (State.search 65 84 43 4) chunk1252) (E (J 139 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 355 D) D)) (E (J 361 D) D)) D) (E (J 371 D) D)) D) D) D) D) D) (E (J 411 D) D)) D) D) D) D) D) (E (J 465 D) D)) (E (J 477 D) D)) D) (E (J 501 D) D)) (E (J 515 D) D)) D) D) D) D) (E (J 607 D) D)) (E (J 629 D) D)) D) D) (E (J 717 D) D)) D) D) (E (J 843 D) D)) D) (E (J 961 D) D)) D) D) (E (J 1239 D) D)) D) D) (E (J 1803 D) D)) (E (J 2145 D) D)) D) D) D) D)) (E (J 151 D) D))) D) (E (J 217 (P (P (P (P (P (P (P (P (P D D) (E (J 3313 D) D)) D) (E (J 4403 D) D)) (E (J 5299 D) D)) D) (E (J 9087 D) D)) D) D)) (E (J 257 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1253 : (State.search 65 84 37 4).Closed :=
  checkCertificate_sound cert_chunk1253 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1254 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 229 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 281 D) D)) D) D) D) (E (J 379 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 297 D) D)) D) (E (J 339 D) D)) D) D) D) (E (J 493 D) D)) D) D) (E (J 819 D) D)) D) D)) D) D) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P D (E (J 397 D) D)) (E (J 431 D) D)) D) (E (J 521 D) D)) D) D) D) (E (J 1005 D) D)) D) D) (E (J 5227 D) D))) D)) (E (J 83 (P (P (P (P (P (P (P (P (P (P D (E (J 469 D) D)) (E (J 515 D) D)) D) (E (J 651 D) D)) D) D) D) (E (J 1629 D) D)) D) D)) D)) D) (E (J 89 (P (P (P (P (P (P (P (P D D) (E (J 771 D) D)) (E (J 903 D) D)) D) (E (J 1425 D) D)) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1254 : (State.search 845 1098 67 4).Closed :=
  checkCertificate_sound cert_chunk1254 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1255 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (P (P D D) D) D)) D) D)) D) D) (E (P (P (P (P (P (P D D) (E (P (P (P D (E (J 3759 D) D)) D) D) D)) D) (E (J 169 (P (P (P D D) (E (J 8333 D) D)) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 171 (P (P D D) (E (J 68537 D) D))) D)) D) (E (J 177 D) D)) D) D) (E (J 183 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 175 D) D)) D) (E (J 179 D) D)) D) D) (E (J 187 D) D)) D) D) (E (J 197 D) D)) D)) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 183 D) D)) D) D) (E (J 191 D) D)) D) (E (J 195 D) D)) D) D) (E (J 205 D) D)) D) D) (E (J 217 D) D)) (E (J 221 D) D)) D) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1255 : (State.search 55 72 139 4).Closed :=
  checkCertificate_sound cert_chunk1255 _ (by decide +kernel)

end OddValuation17
