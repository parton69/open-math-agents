import OddValuation17.Certificate153

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1232 : Certificate := (P (P (P (S (State.search 3965 5208 109 3) chunk1231) (E (J 175 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 553 D) D)) D) D) (E (J 583 D) D)) D) D) D) D) (E (J 645 D) D)) (E (J 659 D) D)) D) D) (E (J 711 D) D)) D) (E (J 751 D) D)) (E (J 773 D) D)) D) (E (J 823 D) D)) D) D) D) D) D) (E (J 1039 D) D)) D) D) D) D) D) (E (J 1477 D) D)) (E (J 1597 D) D)) D) (E (J 1917 D) D)) (E (J 2137 D) D)) D) D) D) D) (E (J 5555 D) D)) (E (J 8431 D) D)) D)) D)) D) (E (J 187 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 651 D) D)) D) D) (E (J 691 D) D)) D) D) (E (J 739 D) D)) D) D) D) D) (E (J 841 D) D)) (E (J 865 D) D)) D) D) (E (J 955 D) D)) D) (E (J 1027 D) D)) (E (J 1069 D) D)) D) (E (J 1167 D) D)) D) D) D) D) D) (E (J 1661 D) D)) D) D) D) D) D) (E (J 3149 D) D)) (E (J 3747 D) D)) D) (E (J 6167 D) D)) (E (J 9243 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1232 : (State.search 3965 5208 103 3).Closed :=
  checkCertificate_sound cert_chunk1232 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1233 : Certificate := (P (P (P (S (State.search 3965 5208 103 3) chunk1232) (E (J 193 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 743 D) D)) D) D) (E (J 795 D) D)) D) D) (E (J 859 D) D)) D) D) D) D) (E (J 1001 D) D)) (E (J 1037 D) D)) D) D) (E (J 1167 D) D)) D) (E (J 1277 D) D)) (E (J 1343 D) D)) D) (E (J 1503 D) D)) D) D) D) D) D) (E (J 2429 D) D)) D) D) D) D) D) (E (J 7861 D) D)) (E (J 13083 D) D)) D)) D)) D) (E (J 209 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 975 D) D)) D) D) (E (J 1063 D) D)) D) D) (E (J 1173 D) D)) D) D) (E (J 1317 D) D)) D) D) D) D) (E (J 1681 D) D)) (E (J 1785 D) D)) D) D) (E (J 2207 D) D)) D) (E (J 2643 D) D)) (E (J 2941 D) D)) D) (E (J 3827 D) D)) D) D) D) D) D) (E (J 135335 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1233 : (State.search 3965 5208 97 3).Closed :=
  checkCertificate_sound cert_chunk1233 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1234 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (P (P (P (P (P (P D (E (J 213 D) D)) D) D) D) D) D) D)) (E (P (P (P (P (P (P (P D (E (J 215 D) D)) D) D) D) D) D) (E (J 229 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 219 D) D)) D) D) D) D) D) (E (J 233 D) D)) (E (J 237 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 221 D) D)) D) D) D) D) D) (E (J 237 D) D)) (E (J 239 D) D)) D) (E (J 247 D) D)) D)) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 237 D) D)) D) D) D) D) D) (E (J 255 D) D)) (E (J 257 D) D)) D) (E (J 265 D) D)) (E (J 269 D) D)) D) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1234 : (State.search 3835 5040 181 3).Closed :=
  checkCertificate_sound cert_chunk1234 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1235 : Certificate := (P (P (P (P (P (P (P (S (State.search 3835 5040 181 3) chunk1234) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 241 D) D)) D) D) D) D) D) (E (J 259 D) D)) (E (J 261 D) D)) D) (E (J 269 D) D)) (E (J 273 D) D)) D) D) D) D) (E (J 297 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 237 D) D)) D) D) D) D) D) (E (J 253 D) D)) D) D) D) D) D) (E (J 273 D) D)) (E (J 275 D) D)) D) (E (J 285 D) D)) (E (J 289 D) D)) D) D) D) D) (E (J 315 D) D)) (E (J 321 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 245 D) D)) D) (E (J 249 D) D)) D) D) D) D) D) (E (J 267 D) D)) D) D) D) D) D) (E (J 289 D) D)) (E (J 293 D) D)) D) (E (J 301 D) D)) (E (J 307 D) D)) D) D) D) D) (E (J 337 D) D)) (E (J 343 D) D)) D) D) (E (J 369 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1235 : (State.search 3835 5040 167 3).Closed :=
  checkCertificate_sound cert_chunk1235 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1236 : Certificate := (P (P (P (P (P (S (State.search 3835 5040 167 3) chunk1235) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 251 D) D)) (E (J 253 D) D)) D) (E (J 259 D) D)) D) D) D) D) D) (E (J 277 D) D)) D) D) D) D) D) (E (J 301 D) D)) (E (J 305 D) D)) D) (E (J 315 D) D)) (E (J 321 D) D)) D) D) D) D) (E (J 355 D) D)) (E (J 363 D) D)) D) D) (E (J 389 D) D)) D) D) (E (J 423 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 267 D) D)) (E (J 269 D) D)) D) (E (J 275 D) D)) D) D) D) D) D) (E (J 297 D) D)) D) D) D) D) D) (E (J 323 D) D)) (E (J 329 D) D)) D) (E (J 341 D) D)) (E (J 347 D) D)) D) D) D) D) (E (J 387 D) D)) (E (J 395 D) D)) D) D) (E (J 429 D) D)) D) D) (E (J 469 D) D)) D) (E (J 505 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1236 : (State.search 3835 5040 157 3).Closed :=
  checkCertificate_sound cert_chunk1236 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1237 : Certificate := (P (P (P (P (S (State.search 3835 5040 157 3) chunk1236) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 281 D) D)) D) (E (J 287 D) D)) (E (J 289 D) D)) D) (E (J 297 D) D)) D) D) D) D) D) (E (J 321 D) D)) D) D) D) D) D) (E (J 353 D) D)) (E (J 359 D) D)) D) (E (J 373 D) D)) (E (J 381 D) D)) D) D) D) D) (E (J 427 D) D)) (E (J 439 D) D)) D) D) (E (J 481 D) D)) D) D) (E (J 533 D) D)) D) (E (J 579 D) D)) D) D) (E (J 669 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 287 D) D)) D) (E (J 293 D) D)) (E (J 297 D) D)) D) (E (J 305 D) D)) D) D) D) D) D) (E (J 329 D) D)) D) D) D) D) D) (E (J 363 D) D)) (E (J 371 D) D)) D) (E (J 385 D) D)) (E (J 395 D) D)) D) D) D) D) (E (J 445 D) D)) (E (J 457 D) D)) D) D) (E (J 501 D) D)) D) D) (E (J 559 D) D)) D) (E (J 609 D) D)) D) D) (E (J 711 D) D)) D) D) (E (J 865 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1237 : (State.search 3835 5040 149 3).Closed :=
  checkCertificate_sound cert_chunk1237 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1238 : Certificate := (P (P (P (P (P (P (S (State.search 3835 5040 149 3) chunk1237) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 319 D) D)) (E (J 321 D) D)) D) D) (E (J 333 D) D)) D) (E (J 343 D) D)) (E (J 347 D) D)) D) (E (J 357 D) D)) D) D) D) D) D) (E (J 391 D) D)) D) D) D) D) D) (E (J 441 D) D)) (E (J 451 D) D)) D) (E (J 473 D) D)) (E (J 487 D) D)) D) D) D) D) (E (J 565 D) D)) (E (J 585 D) D)) D) D) (E (J 661 D) D)) D) D) (E (J 765 D) D)) D) (E (J 861 D) D)) D) D) (E (J 1077 D) D)) D) D) (E (J 1479 D) D)) (E (J 1701 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 329 D) D)) (E (J 333 D) D)) D) D) (E (J 345 D) D)) D) (E (J 355 D) D)) (E (J 359 D) D)) D) (E (J 371 D) D)) D) D) D) D) D) (E (J 409 D) D)) D) D) D) D) D) (E (J 463 D) D)) (E (J 473 D) D)) D) (E (J 499 D) D)) (E (J 513 D) D)) D) D) D) D) (E (J 601 D) D)) (E (J 623 D) D)) D) D) (E (J 709 D) D)) D) D) (E (J 831 D) D)) D) (E (J 947 D) D)) D) D) (E (J 1213 D) D)) D) D) (E (J 1747 D) D)) (E (J 2067 D) D)) D) D) D) D) (E (J 238999 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1238 : (State.search 3835 5040 137 3).Closed :=
  checkCertificate_sound cert_chunk1238 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1239 : Certificate := (P (P (P (P (P (S (State.search 3835 5040 137 3) chunk1238) D) D) (E (J 145 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 369 D) D)) (E (J 375 D) D)) D) D) (E (J 391 D) D)) D) (E (J 403 D) D)) (E (J 409 D) D)) D) (E (J 423 D) D)) D) D) D) D) D) (E (J 473 D) D)) D) D) D) D) D) (E (J 547 D) D)) (E (J 563 D) D)) D) (E (J 597 D) D)) (E (J 617 D) D)) D) D) D) D) (E (J 751 D) D)) (E (J 787 D) D)) D) D) (E (J 927 D) D)) D) D) (E (J 1149 D) D)) D) (E (J 1379 D) D)) D) D) (E (J 2033 D) D)) D) D) (E (J 4163 D) D)) (E (J 6585 D) D)) D)) D)) D) (E (J 149 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 405 D) D)) (E (J 411 D) D)) D) D) (E (J 431 D) D)) D) (E (J 445 D) D)) (E (J 453 D) D)) D) (E (J 469 D) D)) D) D) D) D) D) (E (J 533 D) D)) D) D) D) D) D) (E (J 629 D) D)) (E (J 649 D) D)) D) (E (J 697 D) D)) (E (J 723 D) D)) D) D) D) D) (E (J 915 D) D)) (E (J 969 D) D)) D) D) (E (J 1193 D) D)) D) D) (E (J 1581 D) D)) D) (E (J 2057 D) D)) D) D) (E (J 3951 D) D)) D) D) (E (J 636359 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1239 : (State.search 3835 5040 127 3).Closed :=
  checkCertificate_sound cert_chunk1239 _ (by decide +kernel)

end OddValuation17
