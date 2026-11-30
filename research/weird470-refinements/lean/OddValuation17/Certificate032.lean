import OddValuation17.Certificate031

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk256 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 237 D) D)) D) (E (J 241 D) D)) (E (J 243 D) D)) D) (E (J 249 D) D)) D) D) D) D) D) (E (J 265 D) D)) D) D) D) D) D) (E (J 287 D) D)) (E (J 291 D) D)) D) (E (J 299 D) D)) (E (J 305 D) (E (J 307 D) D))) D) D) D) D) (E (J 335 D) (E (J 337 D) D))) (E (J 341 D) (E (J 345 D) D))) D) D) (E (J 365 D) (E (J 369 D) D))) D) D) (E (J 395 D) (E (J 401 D) D))) D) (E (J 419 D) (E (J 427 D) D))) D) D) (E (J 465 D) (E (J 475 D) D))) D) D) (E (J 527 D) (E (J 539 D) D))) (E (J 553 D) (E (J 567 D) D))) D) D) D) D) (E (J 753 D) (E (J 783 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk256 : (State.search 5555 7344 139 2).Closed :=
  checkCertificate_sound cert_chunk256 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk257 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 243 D) D)) D) (E (J 247 D) D)) (E (J 249 D) D)) D) (E (J 255 D) D)) D) D) D) D) D) (E (J 271 D) D)) D) D) D) D) D) (E (J 295 D) D)) (E (J 299 D) D)) D) (E (J 309 D) D)) (E (J 315 D) D)) D) D) D) D) (E (J 345 D) D)) (E (J 353 D) D)) D) D) (E (J 379 D) D)) D) D) (E (J 411 D) D)) D) (E (J 437 D) D)) D) D) (E (J 487 D) D)) D) D) (E (J 555 D) D)) (E (J 585 D) D)) D) D) D) D) (E (J 811 D) D)) (E (J 887 D) D)) D) D) (E (J 1257 D) D)) D) (E (J 1797 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk257 : (State.search 561055 741816 123 2).Closed :=
  checkCertificate_sound cert_chunk257 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk258 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 253 D) D)) (E (J 255 D) D)) D) D) (E (J 261 D) D)) D) (E (J 267 D) D)) (E (J 269 D) D)) D) (E (J 275 D) D)) D) D) D) D) D) (E (J 297 D) D)) D) D) D) D) D) (E (J 325 D) D)) (E (J 329 D) D)) D) (E (J 341 D) (E (J 345 D) D))) (E (J 347 D) (E (J 351 D) D))) D) D) D) D) (E (J 387 D) (E (J 391 D) D))) (E (J 397 D) (E (J 401 D) D))) D) D) (E (J 429 D) (E (J 435 D) D))) D) D) (E (J 471 D) (E (J 479 D) D))) D) (E (J 505 D) (E (J 515 D) D))) D) D) (E (J 573 D) (E (J 587 D) D))) D) D) (E (J 669 D) (E (J 689 D) D))) (E (J 711 D) (E (J 735 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk258 : (State.search 5335 7056 149 2).Closed :=
  checkCertificate_sound cert_chunk258 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk259 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 259 D) D)) (E (J 261 D) D)) D) D) (E (J 269 D) D)) D) (E (J 275 D) D)) (E (J 277 D) D)) D) (E (J 285 D) D)) D) D) D) D) D) (E (J 307 D) D)) D) D) D) D) D) (E (J 335 D) D)) (E (J 341 D) D)) D) (E (J 355 D) D)) (E (J 361 D) D)) D) D) D) D) (E (J 403 D) D)) (E (J 413 D) D)) D) D) (E (J 449 D) D)) D) D) (E (J 495 D) D)) D) (E (J 533 D) D)) D) D) (E (J 609 D) D)) D) D) (E (J 721 D) D)) (E (J 769 D) D)) D) D) D) D) (E (J 1221 D) D)) (E (J 1399 D) D)) D) D) (E (J 2611 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk259 : (State.search 517495 684504 131 2).Closed :=
  checkCertificate_sound cert_chunk259 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk260 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 279 D) D)) D) D) (E (J 285 D) D)) (E (J 289 D) D)) D) D) (E (J 295 D) D)) D) D) (E (J 303 D) D)) D) D) (E (J 313 D) D)) D) D) D) D) (E (J 329 D) D)) (E (J 333 D) D)) D) D) (E (J 345 D) D)) D) (E (J 355 D) D)) (E (J 359 D) D)) D) (E (J 369 D) D)) D) D) D) D) D) (E (J 409 D) D)) D) D) D) D) D) (E (J 461 D) D)) (E (J 473 D) (E (J 479 D) D))) D) (E (J 497 D) (E (J 505 D) D))) (E (J 511 D) (E (J 519 D) D))) D) D) D) D) (E (J 599 D) (E (J 611 D) D))) (E (J 623 D) (E (J 635 D) D))) D) D) (E (J 707 D) (E (J 725 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk260 : (State.search 4895 6480 173 2).Closed :=
  checkCertificate_sound cert_chunk260 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk261 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 315 D) D)) D) D) (E (J 325 D) D)) D) D) D) D) (E (J 343 D) D)) (E (J 347 D) D)) D) D) (E (J 361 D) D)) D) (E (J 371 D) D)) (E (J 377 D) D)) D) (E (J 387 D) D)) D) D) D) D) D) (E (J 431 D) D)) D) D) D) D) D) (E (J 491 D) D)) (E (J 503 D) D)) D) (E (J 531 D) D)) (E (J 547 D) D)) D) D) D) D) (E (J 649 D) D)) (E (J 675 D) D)) D) D) (E (J 777 D) D)) D) D) (E (J 925 D) D)) D) (E (J 1069 D) D)) D) D) (E (J 1425 D) D)) D) D) (E (J 2221 D) D)) (E (J 2761 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk261 : (State.search 435655 576792 145 2).Closed :=
  checkCertificate_sound cert_chunk261 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk262 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 55 72 105 3) chunk253) (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (S (State.search 5665 7488 137 2) chunk254) D) D) (E (J 923 D) (E (J 975 D) D))) D) (E (J 1185 D) (E (J 1277 D) D))) D) D) D) D) D) D)) (S (State.power 55 72 103 2 2) chunk255))) (E (J 117 (P (P (P (P (P (P (P (P (P (P (S (State.search 5555 7344 139 2) chunk256) (E (J 817 D) (E (J 853 D) D))) D) D) (E (J 1121 D) (E (J 1197 D) D))) D) (E (J 1529 D) (E (J 1689 D) D))) D) D) D) D)) (E (J 117 (P (P (S (State.search 561055 741816 123 2) chunk257) D) D)) D))) D) (E (J 123 (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 5335 7056 149 2) chunk258) D) D) D) D) (E (J 1081 D) (E (J 1145 D) D))) (E (J 1219 D) (E (J 1303 D) D))) D) D) (E (J 2049 D) (E (J 2323 D) D))) D) (E (J 4009 D) (E (J 5319 D) D))) D)) (E (J 123 (P (P (P (S (State.search 517495 684504 131 2) chunk259) D) (E (J 6931 D) D)) D)) D))) D) D) D) (E (J 137 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 4895 6480 173 2) chunk260) D) D) (E (J 829 D) (E (J 855 D) D))) D) (E (J 943 D) (E (J 977 D) D))) D) D) (E (J 1209 D) (E (J 1271 D) D))) D) D) (E (J 1739 D) (E (J 1881 D) D))) (E (J 2053 D) (E (J 2261 D) D))) D) D) D) D) (E (J 135937 D) D))) (E (J 141 (P (S (State.search 435655 576792 145 2) chunk261) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk262 : (State.search 55 72 89 3).Closed :=
  checkCertificate_sound cert_chunk262 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk263 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 315 D) D)) D) (E (J 319 D) D)) D) D) D) D) D) D) (E (J 337 D) D)) D) D) D) D) (E (J 351 D) D)) (E (J 355 D) D)) D) (E (J 361 D) D)) D) D) (E (J 371 D) D)) (E (J 375 D) D)) D) D) (E (J 387 D) D)) D) D) (E (J 401 D) D)) D) D) (E (J 417 D) D)) D) D) D) D) (E (J 447 D) D)) (E (J 455 D) D)) D) D) (E (J 477 D) D)) D) (E (J 495 D) D)) (E (J 505 D) D)) D) (E (J 527 D) D)) D) D) D) D) D) (E (J 607 D) D)) D) D) D) D) D) (E (J 735 D) (E (J 749 D) D))) (E (J 763 D) (E (J 779 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk263 : (State.search 4565 6048 197 2).Closed :=
  checkCertificate_sound cert_chunk263 _ (by decide +kernel)

end OddValuation17
