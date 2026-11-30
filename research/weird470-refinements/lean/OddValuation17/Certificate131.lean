import OddValuation17.Certificate130

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1048 : Certificate := (P (P (P (S (State.search 2755 3600 109 3) chunk1047) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 187 D) D)) (E (J 189 D) D)) D) D) (E (J 195 D) D)) D) D) (E (J 203 D) D)) D) (E (J 211 D) D)) D) D) (E (J 221 D) D)) D) D) (E (J 235 D) D)) (E (J 239 D) D)) D) D) D) D) (E (J 271 D) D)) (E (J 279 D) D)) D) D) (E (J 307 D) D)) D) (E (J 331 D) D)) D) D) D) D) D) D) (E (J 487 D) D)) D) (E (J 577 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 199 D) D)) (E (J 203 D) D)) D) D) (E (J 211 D) D)) D) D) (E (J 221 D) D)) D) (E (J 227 D) D)) D) D) (E (J 241 D) D)) D) D) (E (J 255 D) D)) (E (J 261 D) D)) D) D) D) D) (E (J 299 D) D)) (E (J 309 D) D)) D) D) (E (J 345 D) D)) D) (E (J 375 D) D)) D) D) D) D) D) D) (E (J 591 D) D)) D) (E (J 729 D) D)) (E (J 831 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1048 : (State.search 2755 3600 103 3).Closed :=
  checkCertificate_sound cert_chunk1048 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1049 : Certificate := (P (P (P (S (State.search 2755 3600 103 3) chunk1048) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 195 D) D)) D) D) D) D) (E (J 207 D) D)) (E (J 211 D) D)) D) D) (E (J 219 D) D)) D) D) (E (J 229 D) D)) D) (E (J 237 D) D)) D) D) (E (J 251 D) D)) D) D) (E (J 269 D) D)) (E (J 275 D) D)) D) D) D) D) (E (J 317 D) D)) (E (J 329 D) D)) D) D) (E (J 369 D) D)) D) (E (J 405 D) D)) D) D) D) D) D) D) (E (J 665 D) D)) D) (E (J 847 D) D)) (E (J 989 D) D)) D) (E (J 1535 D) D)) D)) D) (E (J 99 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 203 D) D)) (E (J 205 D) D)) D) (E (J 211 D) D)) (E (J 213 D) D)) D) D) D) D) (E (J 227 D) D)) (E (J 231 D) D)) D) D) (E (J 241 D) D)) D) D) (E (J 253 D) D)) D) (E (J 263 D) D)) D) D) (E (J 281 D) D)) D) D) (E (J 301 D) D)) (E (J 311 D) D)) D) D) D) D) (E (J 365 D) D)) (E (J 379 D) D)) D) D) (E (J 433 D) D)) D) (E (J 483 D) D)) D) D) D) D) D) D) (E (J 909 D) D)) D) (E (J 1287 D) D)) (E (J 1647 D) D)) D) (E (J 4043 D) D)) (E (J 17581 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1049 : (State.search 2755 3600 97 3).Closed :=
  checkCertificate_sound cert_chunk1049 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1050 : Certificate := (P (P (P (P (P (S (State.search 2755 3600 97 3) chunk1049) D) D) D) (E (J 109 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 235 D) D)) D) D) D) D) D) (E (J 251 D) D)) (E (J 255 D) D)) D) (E (J 261 D) D)) (E (J 265 D) D)) D) D) D) D) (E (J 287 D) D)) (E (J 291 D) D)) D) D) (E (J 309 D) D)) D) D) (E (J 331 D) D)) D) (E (J 347 D) D)) D) D) (E (J 377 D) D)) D) D) (E (J 417 D) D)) (E (J 433 D) D)) D) D) D) D) (E (J 547 D) D)) (E (J 581 D) D)) D) D) (E (J 721 D) D)) D) (E (J 869 D) D)) D) D) D) D) D) D) (E (J 5501 D) D)) D)) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1050 : (State.search 2755 3600 87 3).Closed :=
  checkCertificate_sound cert_chunk1050 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1051 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 247 D) D)) (E (J 249 D) D)) D) D) (E (J 255 D) D)) D) (E (J 261 D) D)) (E (J 263 D) D)) D) (E (J 269 D) D)) D) D) D) D) D) (E (J 289 D) D)) D) D) D) D) D) (E (J 315 D) D)) (E (J 319 D) D)) D) (E (J 331 D) D)) (E (J 337 D) D)) D) D) D) D) (E (J 373 D) D)) (E (J 381 D) D)) D) D) (E (J 411 D) D)) D) D) (E (J 451 D) D)) D) (E (J 481 D) D)) D) D) (E (J 543 D) D)) D) D) (E (J 629 D) D)) (E (J 665 D) D)) D) D) D) D) (E (J 979 D) D)) (E (J 1091 D) D)) D) D) (E (J 1709 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1051 : (State.search 228665 302400 131 2).Closed :=
  checkCertificate_sound cert_chunk1051 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1052 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 269 D) D)) D) D) (E (J 277 D) D)) D) D) D) D) (E (J 289 D) D)) (E (J 293 D) D)) D) D) (E (J 303 D) D)) D) (E (J 309 D) D)) (E (J 313 D) D)) D) (E (J 321 D) D)) D) D) D) D) D) (E (J 349 D) D)) D) D) D) D) D) (E (J 387 D) D)) (E (J 395 D) D)) D) (E (J 413 D) D)) (E (J 423 D) D)) D) D) D) D) (E (J 481 D) D)) (E (J 495 D) D)) D) D) (E (J 547 D) D)) D) D) (E (J 619 D) D)) D) (E (J 679 D) D)) D) D) (E (J 807 D) D)) D) D) (E (J 1013 D) D)) (E (J 1113 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1052 : (State.search 217645 288000 149 2).Closed :=
  checkCertificate_sound cert_chunk1052 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1053 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 317 D) D)) D) D) D) D) (E (J 329 D) D)) (E (J 331 D) D)) D) (E (J 337 D) D)) D) D) (E (J 347 D) D)) (E (J 351 D) D)) D) D) (E (J 361 D) D)) D) D) (E (J 373 D) D)) D) D) (E (J 387 D) D)) D) D) D) D) (E (J 413 D) D)) (E (J 419 D) D)) D) D) (E (J 439 D) D)) D) (E (J 453 D) D)) (E (J 461 D) D)) D) (E (J 479 D) D)) D) D) D) D) D) (E (J 545 D) D)) D) D) D) D) D) (E (J 645 D) D)) (E (J 667 D) D)) D) (E (J 717 D) D)) (E (J 747 D) D)) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1053 : (State.search 201115 266400 185 2).Closed :=
  checkCertificate_sound cert_chunk1053 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1054 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 329 D) D)) D) (E (J 333 D) D)) (E (J 337 D) D)) D) (E (J 341 D) D)) D) D) D) D) D) D) (E (J 361 D) D)) D) D) D) D) (E (J 377 D) D)) (E (J 381 D) D)) D) (E (J 387 D) D)) D) D) (E (J 401 D) D)) (E (J 405 D) D)) D) D) (E (J 419 D) D)) D) D) (E (J 435 D) D)) D) D) (E (J 453 D) D)) D) D) D) D) (E (J 491 D) D)) (E (J 499 D) D)) D) D) (E (J 527 D) D)) D) (E (J 549 D) D)) (E (J 561 D) D)) D) (E (J 585 D) D)) D) D) D) D) D) (E (J 689 D) D)) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1054 : (State.search 195605 259200 205 2).Closed :=
  checkCertificate_sound cert_chunk1054 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1055 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 2755 3600 87 3) chunk1050) D) (E (J 121 (P (P (P (P (S (State.search 228665 302400 131 2) chunk1051) D) (E (J 2887 D) D)) D) D)) D)) D) (E (J 131 (P (P (P (P (P (P (P (P (S (State.search 217645 288000 149 2) chunk1052) D) D) D) D) (E (J 2389 D) D)) (E (J 3183 D) D)) D) D)) D)) D) D) (E (J 151 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 201115 266400 185 2) chunk1053) D) (E (J 951 D) D)) (E (J 1011 D) D)) D) D) (E (J 1255 D) D)) D) D) (E (J 1695 D) D)) D) (E (J 2253 D) D)) D) D) (E (J 4743 D) D)) D) D)) (E (J 155 D) D))) (E (J 161 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 195605 259200 205 2) chunk1054) D) D) (E (J 857 D) D)) (E (J 895 D) D)) D) (E (J 989 D) D)) (E (J 1043 D) D)) D) D) D) D) (E (J 1493 D) D)) (E (J 1643 D) D)) D) D) (E (J 2405 D) D)) D) D) (E (J 4779 D) D)) D) (E (J 15821 D) D))) (E (J 165 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1055 : (State.search 2755 3600 71 3).Closed :=
  checkCertificate_sound cert_chunk1055 _ (by decide +kernel)

end OddValuation17
