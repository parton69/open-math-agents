import OddValuation17.Certificate156

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1256 : Certificate := (P (P (P (P (P (P (S (State.search 55 72 139 4) chunk1255) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 187 D) D)) D) D) (E (J 195 D) D)) D) (E (J 201 D) D)) D) D) (E (J 211 D) D)) D) D) (E (J 221 D) D)) (E (J 227 D) D)) D) D) D) D) (E (J 255 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 199 D) D)) D) D) (E (J 207 D) D)) D) (E (J 215 D) D)) D) D) (E (J 227 D) D)) D) D) (E (J 239 D) D)) (E (J 245 D) D)) D) D) D) D) (E (J 279 D) D)) (E (J 287 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 201 D) D)) D) D) (E (J 209 D) D)) D) D) (E (J 219 D) D)) D) (E (J 227 D) D)) D) D) (E (J 239 D) D)) D) D) (E (J 255 D) D)) (E (J 261 D) D)) D) D) D) D) (E (J 299 D) D)) (E (J 307 D) D)) D) D) (E (J 343 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1256 : (State.search 55 72 127 4).Closed :=
  checkCertificate_sound cert_chunk1256 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1257 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 55 72 127 4) chunk1256) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 247 D) D)) (E (J 251 D) D)) D) D) (E (J 263 D) D)) D) D) (E (J 279 D) D)) D) (E (J 291 D) D)) D) D) (E (J 313 D) D)) D) D) (E (J 339 D) D)) (E (J 349 D) D)) D) D) D) D) (E (J 421 D) D)) (E (J 439 D) D)) D) D) (E (J 515 D) D)) D) (E (J 589 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 269 D) D)) (E (J 273 D) D)) D) D) (E (J 289 D) D)) D) D) (E (J 307 D) D)) D) (E (J 321 D) D)) D) D) (E (J 347 D) D)) D) D) (E (J 381 D) D)) (E (J 395 D) D)) D) D) D) D) (E (J 487 D) D)) (E (J 513 D) D)) D) D) (E (J 619 D) D)) D) (E (J 727 D) D)) D) D) D) D) D) D) (E (J 2461 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1257 : (State.search 55 72 109 4).Closed :=
  checkCertificate_sound cert_chunk1257 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1258 : Certificate := (P (P (P (S (State.search 55 72 109 4) chunk1257) (E (J 109 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 281 D) D)) (E (J 287 D) D)) D) D) (E (J 303 D) D)) D) D) (E (J 323 D) D)) D) (E (J 339 D) D)) D) D) (E (J 369 D) D)) D) D) (E (J 407 D) D)) (E (J 423 D) D)) D) D) D) D) (E (J 531 D) D)) (E (J 563 D) D)) D) D) (E (J 691 D) D)) D) (E (J 829 D) D)) D) D) D) D) D) D) (E (J 4233 D) D)) D)) D)) D) (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 313 D) D)) (E (J 319 D) D)) D) D) (E (J 341 D) D)) D) D) (E (J 367 D) D)) D) (E (J 387 D) D)) D) D) (E (J 427 D) D)) D) D) (E (J 477 D) D)) (E (J 499 D) D)) D) D) D) D) (E (J 657 D) D)) (E (J 705 D) D)) D) D) (E (J 923 D) D)) D) (E (J 1183 D) D)) D) D) D) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1258 : (State.search 55 72 103 4).Closed :=
  checkCertificate_sound cert_chunk1258 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1259 : Certificate := (P (P (P (S (State.search 55 72 103 4) chunk1258) (E (J 117 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 333 D) D)) (E (J 341 D) D)) D) D) (E (J 365 D) D)) D) D) (E (J 395 D) D)) D) (E (J 419 D) D)) D) D) (E (J 465 D) D)) D) D) (E (J 525 D) D)) (E (J 551 D) D)) D) D) D) D) (E (J 751 D) D)) (E (J 815 D) D)) D) D) (E (J 1119 D) D)) D) (E (J 1529 D) D)) D) D) D) D)) D)) D) (E (J 123 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 347 D) D)) D) D) D) D) (E (J 385 D) D)) (E (J 395 D) D)) D) D) (E (J 427 D) D)) D) D) (E (J 469 D) D)) D) (E (J 505 D) D)) D) D) (E (J 573 D) D)) D) D) (E (J 669 D) D)) (E (J 711 D) D)) D) D) D) D) (E (J 1081 D) D)) (E (J 1219 D) D)) D) D) (E (J 2047 D) D)) D) (E (J 4007 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1259 : (State.search 55 72 97 4).Closed :=
  checkCertificate_sound cert_chunk1259 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1260 : Certificate := (P (P (P (P (P (P (P (S (State.search 55 72 97 4) chunk1259) D) D) D) (E (J 137 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 497 D) D)) (E (J 511 D) D)) D) D) D) D) (E (J 599 D) D)) (E (J 621 D) D)) D) D) (E (J 707 D) D)) D) D) (E (J 827 D) D)) D) (E (J 943 D) D)) D) D) (E (J 1209 D) D)) D) D) (E (J 1737 D) D)) (E (J 2053 D) D)) D) D) D) D) (E (J 135935 D) D))) D)) D) D) (E (J 155 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 733 D) D)) (E (J 763 D) D)) D) (E (J 829 D) D)) (E (J 867 D) D)) D) D) D) D) (E (J 1157 D) D)) (E (J 1245 D) D)) D) D) (E (J 1639 D) D)) D) D) (E (J 2481 D) D)) D) (E (J 3893 D) D)) D) D) (E (J 42143 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1260 : (State.search 55 72 83 4).Closed :=
  checkCertificate_sound cert_chunk1260 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1261 : Certificate := (P (P (P (S (State.search 5 6 17 5) chunk1166) D) (E (J 31 (P (P (S (State.search 65 84 37 4) chunk1253) D) D)) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 845 1098 67 4) chunk1254) D) D) (E (J 103 (P (P D (E (J 4757 D) D)) D)) D)) (E (J 111 D) D)) D) D) (E (J 139 D) D)) D) D) (E (J 211 D) D)) D) (E (J 357 D) D)) (E (J 595 D) (E (J 911 D) D))) D)) (E (J 37 (P (P (P (P (P (P (P (P (P D D) (E (J 149 D) D)) D) D) (E (J 231 D) D)) D) (E (J 421 D) D)) (E (J 795 D) D)) D)) (E (J 37 D) (E (J 37 D) D)))))) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 55 72 83 4) chunk1260) D) (E (J 171 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 1319 D) D)) (E (J 1413 D) D)) D) (E (J 1659 D) D)) (E (J 1821 D) D)) D) D) D) D) (E (J 3835 D) D)) (E (J 5015 D) D)) D) D) (E (J 150161 D) D))) D)) D) D) (E (J 209 D) D)) (E (J 227 D) D)) D) (E (J 281 D) (E (J 301 D) D))) D) D) (E (J 477 D) (E (J 547 D) D))) (E (J 647 D) (E (J 793 D) D))) D) D)) (E (J 91 (P (P (P (P (P D (E (J 1051 D) D)) D) (E (J 1831 D) D)) D) D)) (E (J 97 D) (E (J 97 D) (E (J 97 D) D))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1261 : (State.search 5 6 11 5).Closed :=
  checkCertificate_sound cert_chunk1261 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1262 : Certificate := (P (P (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) (E (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 87 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 99 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 109 D) D)) (E (J 113 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 91 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) (E (J 105 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 97 D) D)) D) (E (J 103 D) D)) D) D) (E (J 115 D) D)) (E (J 121 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) (E (J 139 D) D)) (E (J 147 D) D)) D) (E (J 167 D) D)) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1262 : (State.search 1325 1674 59 4).Closed :=
  checkCertificate_sound cert_chunk1262 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1263 : Certificate := (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) D)) D)) D) (E (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 109 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 93 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 103 D) D)) D) (E (J 109 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) (E (J 107 D) D)) D) (E (J 115 D) D)) D) D) (E (J 129 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) (E (J 107 D) D)) D) D) (E (J 117 D) D)) D) (E (J 127 D) D)) D) D) (E (J 145 D) D)) (E (J 155 D) D)) D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1263 : (State.search 1175 1488 61 4).Closed :=
  checkCertificate_sound cert_chunk1263 _ (by decide +kernel)

end OddValuation17
