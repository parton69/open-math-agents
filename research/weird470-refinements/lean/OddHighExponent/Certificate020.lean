import OddHighExponent.Certificate019

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk160 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 447 D) D)) D) (E (J 501 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 523 D) D)) D) (E (J 597 D) D)) D) D) D) D) D) D) (E (J 1415 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 481 D) D)) D) D) (E (J 573 D) D)) D) (E (J 665 D) D)) D) D) D) D) D) D) (E (J 1865 D) D)) D) (E (J 4663 D) D)) D)) D) (E (J 109 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 549 D) D)) (E (J 583 D) D)) D) D) (E (J 723 D) D)) D) (E (J 873 D) D)) D) D) D) D) D) D) (E (J 5657 D) D)) D)) D)) (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 613 D) D)) (E (J 655 D) D)) D) D) (E (J 839 D) D)) D) (E (J 1047 D) D)) D) D) D) D) D) D)) D)) D) (E (J 117 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 817 D) D)) (E (J 893 D) D)) D) D) (E (J 1269 D) D)) D) (E (J 1819 D) D)) D) D) D) D)) D)) D) D) D) (E (J 133 (P (P (P (P (P (P D D) D) D) (E (J 3251 D) D)) (E (J 4921 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk160 : (State.search 9025 11811 89 3).Closed :=
  checkCertificate_sound cert_chunk160 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk161 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 25 31 37 4) chunk133) D) D) (E (P (P (S (State.search 775 992 37 3) chunk136) D) D) (E (P (P (S (State.search 24025 30783 37 3) chunk138) D) D) (E (P (P (P (P D D) (E (J 75 D) D)) D) D) D)))) (E (S (State.search 725 930 31 3) chunk142) (E (P (P (P (P (P (S (State.search 21025 27001 41 3) chunk144) D) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 271 D) D)) (E (J 279 D) D)) D) D) (E (J 307 D) D)) D) (E (J 331 D) D)) D) D) D) D) D) D) (E (J 489 D) D)) D) (E (J 581 D) D)) (E (J 645 D) D)) D) (E (J 839 D) D)) (E (J 999 D) D)) D) (E (J 1679 D) D)) D) D)) (E (J 97 D) D))) D) D) (E (J 171 D) (E (J 209 D) D))) (E (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 91 D) D)) D) D) (E (J 173 D) D)) D)))) D) D) (S (State.power 25 31 23 1 3) chunk152)) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (S (State.search 475 620 67 3) chunk157) D) D) (E (J 197 (S (State.search 28975 38440 199 2) chunk158)) (E (J 209 D) D))) (E (J 223 (P (P (P (P (P (P (P (P (P (P (P (S (State.search 28025 37200 247 2) chunk159) D) D) (E (J 3035 D) D)) (E (J 3391 D) D)) D) D) (E (J 5329 D) D)) D) (E (J 8851 D) D)) (E (J 13391 D) D)) D)) (E (J 237 D) D))) D) D) (E (J 385 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 2337 D) D)) (E (J 2389 D) D)) D) (E (J 2503 D) D)) D) D) D) (E (J 2773 D) D)) D) D) (E (J 3025 D) D)) D) (E (J 3225 D) D)) D) D) (E (J 3591 D) D)) (E (J 3735 D) D)) D) D) D) D) (E (J 4699 D) D)) (E (J 4963 D) D)) D) D) D) D) (E (J 6979 D) D)) D) D) D) (E (J 10569 D) D)) D) (E (J 14379 D) D)) D) D) D) (E (J 55951 D) D)) D)) (E (J 445 D) D))) D) D) (E (J 4463 D) D))) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 9025 11811 89 3) chunk160) D) D) (E (J 149 D) D)) D) (E (J 163 D) D)) D) D) (E (J 197 D) D)) (E (J 213 D) D)) D) (E (J 259 D) D)) D) D) (E (J 417 D) D)) (E (J 541 D) D)) D) D)) (E (J 53 (P (P (P D (E (J 585 D) D)) D) D)) (E (J 53 D) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk161 : (State.search 25 31 19 4).Closed :=
  checkCertificate_sound cert_chunk161 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk162 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (P (P D D) (E (J 199 D) D)) D)) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 203 D) D)) (E (J 207 D) D)) D) (E (J 211 D) D)) (E (J 213 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 207 D) D)) (E (J 209 D) D)) D) (E (J 213 D) D)) (E (J 215 D) D)) D) D) D) D) (E (J 231 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 215 D) D)) (E (J 217 D) D)) D) (E (J 223 D) D)) (E (J 225 D) D)) D) D) D) D) (E (J 241 D) D)) (E (J 245 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) D) D) (E (J 225 D) D)) (E (J 227 D) D)) D) (E (J 233 D) D)) (E (J 237 D) D)) D) D) D) D) (E (J 253 D) D)) (E (J 257 D) D)) D) D) (E (J 271 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 219 D) D)) D) D) D) D) D) (E (J 233 D) D)) (E (J 235 D) D)) D) (E (J 241 D) D)) (E (J 245 D) D)) D) D) D) D) (E (J 263 D) D)) (E (J 267 D) D)) D) D) (E (J 283 D) D)) D) D) (E (J 301 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk162 : (State.search 425 558 163 3).Closed :=
  checkCertificate_sound cert_chunk162 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk163 : Certificate := (P (P (P (P (P (P (P (S (State.search 425 558 163 3) chunk162) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 231 D) D)) D) D) D) D) D) (E (J 247 D) D)) (E (J 249 D) D)) D) (E (J 257 D) D)) (E (J 259 D) D)) D) D) D) D) (E (J 281 D) D)) (E (J 285 D) D)) D) D) (E (J 303 D) D)) D) D) (E (J 323 D) D)) D) (E (J 339 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 231 D) D)) D) D) D) D) D) (E (J 245 D) D)) D) D) D) D) D) (E (J 263 D) D)) (E (J 267 D) D)) D) (E (J 273 D) D)) (E (J 279 D) D)) D) D) D) D) (E (J 303 D) D)) (E (J 309 D) D)) D) D) (E (J 327 D) D)) D) D) (E (J 351 D) D)) D) (E (J 371 D) D)) D) D) (E (J 405 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 231 D) D)) D) (E (J 235 D) D)) D) D) D) D) D) (E (J 249 D) D)) D) D) D) D) D) (E (J 269 D) D)) (E (J 273 D) D)) D) (E (J 281 D) D)) (E (J 285 D) D)) D) D) D) D) (E (J 311 D) D)) (E (J 317 D) D)) D) D) (E (J 337 D) D)) D) D) (E (J 363 D) D)) D) (E (J 383 D) D)) D) D) (E (J 421 D) D)) D) D) (E (J 471 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk163 : (State.search 425 558 149 3).Closed :=
  checkCertificate_sound cert_chunk163 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk164 : Certificate := (P (P (P (P (P (P (S (State.search 425 558 149 3) chunk163) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 243 D) D)) (E (J 245 D) D)) D) D) (E (J 251 D) D)) D) (E (J 257 D) D)) (E (J 259 D) D)) D) (E (J 265 D) D)) D) D) D) D) D) (E (J 283 D) D)) D) D) D) D) D) (E (J 309 D) D)) (E (J 313 D) D)) D) (E (J 325 D) D)) (E (J 331 D) D)) D) D) D) D) (E (J 365 D) D)) (E (J 373 D) D)) D) D) (E (J 403 D) D)) D) D) (E (J 439 D) D)) D) (E (J 469 D) D)) D) D) (E (J 527 D) D)) D) D) (E (J 609 D) D)) (E (J 643 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 249 D) D)) (E (J 251 D) D)) D) D) (E (J 259 D) D)) D) (E (J 263 D) D)) (E (J 267 D) D)) D) (E (J 273 D) D)) D) D) D) D) D) (E (J 293 D) D)) D) D) D) D) D) (E (J 319 D) D)) (E (J 325 D) D)) D) (E (J 337 D) D)) (E (J 343 D) D)) D) D) D) D) (E (J 379 D) D)) (E (J 389 D) D)) D) D) (E (J 421 D) D)) D) D) (E (J 461 D) D)) D) (E (J 493 D) D)) D) D) (E (J 559 D) D)) D) D) (E (J 649 D) D)) (E (J 689 D) D)) D) D) D) D) (E (J 1029 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk164 : (State.search 425 558 137 3).Closed :=
  checkCertificate_sound cert_chunk164 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk165 : Certificate := (P (P (P (P (P (S (State.search 425 558 137 3) chunk164) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 261 D) D)) D) D) D) D) (E (J 273 D) D)) (E (J 275 D) D)) D) D) (E (J 283 D) D)) D) (E (J 289 D) D)) (E (J 293 D) D)) D) (E (J 299 D) D)) D) D) D) D) D) (E (J 325 D) D)) D) D) D) D) D) (E (J 357 D) D)) (E (J 363 D) D)) D) (E (J 379 D) D)) (E (J 387 D) D)) D) D) D) D) (E (J 435 D) D)) (E (J 447 D) D)) D) D) (E (J 489 D) D)) D) D) (E (J 543 D) D)) D) (E (J 591 D) D)) D) D) (E (J 685 D) D)) D) D) (E (J 829 D) D)) (E (J 893 D) D)) D) D) D) D) (E (J 1563 D) D)) (E (J 1869 D) D)) D) D) D)) D) (E (J 131 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 265 D) D)) D) D) (E (J 271 D) D)) D) D) (E (J 277 D) D)) D) D) D) D) (E (J 291 D) D)) (E (J 295 D) D)) D) D) (E (J 303 D) D)) D) (E (J 311 D) D)) (E (J 315 D) D)) D) (E (J 323 D) D)) D) D) D) D) D) (E (J 351 D) D)) D) D) D) D) D) (E (J 391 D) D)) (E (J 399 D) D)) D) (E (J 415 D) D)) (E (J 425 D) D)) D) D) D) D) (E (J 485 D) D)) (E (J 499 D) D)) D) D) (E (J 553 D) D)) D) D) (E (J 625 D) D)) D) (E (J 687 D) D)) D) D) (E (J 819 D) D)) D) D) (E (J 1033 D) D)) (E (J 1135 D) D)) D) D) D) D) (E (J 2495 D) D)) (E (J 3373 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk165 : (State.search 425 558 127 3).Closed :=
  checkCertificate_sound cert_chunk165 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk166 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 425 558 127 3) chunk165) D) D) D) D) D) D) (E (J 149 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 313 D) D)) D) D) D) D) (E (J 325 D) D)) (E (J 327 D) D)) D) (E (J 333 D) D)) D) D) (E (J 343 D) D)) (E (J 345 D) D)) D) D) (E (J 355 D) D)) D) D) (E (J 367 D) D)) D) D) (E (J 381 D) D)) D) D) D) D) (E (J 405 D) D)) (E (J 411 D) D)) D) D) (E (J 431 D) D)) D) (E (J 445 D) D)) (E (J 453 D) D)) D) (E (J 469 D) D)) D) D) D) D) D) (E (J 533 D) D)) D) D) D) D) D) (E (J 629 D) D)) (E (J 649 D) D)) D) (E (J 697 D) D)) (E (J 725 D) D)) D) D) D) D) (E (J 915 D) D)) (E (J 969 D) D)) D) D) (E (J 1193 D) D)) D) D) (E (J 1583 D) D)) D) (E (J 2059 D) D)) D) D) (E (J 3961 D) D)) D) D) (E (J 1033205 D) D))) D)) D) (E (J 157 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 319 D) D)) D) (E (J 323 D) D)) (E (J 325 D) D)) D) (E (J 329 D) D)) D) D) D) D) D) D) (E (J 347 D) D)) D) D) D) D) (E (J 363 D) D)) (E (J 367 D) D)) D) (E (J 373 D) D)) D) D) (E (J 385 D) D)) (E (J 389 D) D)) D) D) (E (J 401 D) D)) D) D) (E (J 417 D) D)) D) D) (E (J 433 D) D)) D) D) D) D) (E (J 467 D) D)) (E (J 475 D) D)) D) D) (E (J 501 D) D)) D) (E (J 519 D) D)) (E (J 531 D) D)) D) (E (J 553 D) D)) D) D) D) D) D) (E (J 643 D) D)) D) D) D) D) D) (E (J 789 D) D)) (E (J 821 D) D)) D) (E (J 899 D) D)) (E (J 945 D) D)) D) D) D) D) (E (J 1297 D) D)) (E (J 1411 D) D)) D) D) (E (J 1937 D) D)) D) D) (E (J 3229 D) D)) D) (E (J 6113 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk166 : (State.search 425 558 109 3).Closed :=
  checkCertificate_sound cert_chunk166 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk167 : Certificate := (P (P (P (S (State.search 425 558 109 3) chunk166) (E (J 163 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 337 D) D)) D) (E (J 341 D) D)) (E (J 345 D) D)) D) (E (J 349 D) D)) D) D) D) D) D) D) (E (J 369 D) D)) D) D) D) D) (E (J 387 D) D)) (E (J 391 D) D)) D) (E (J 399 D) D)) D) D) (E (J 411 D) D)) (E (J 417 D) D)) D) D) (E (J 431 D) D)) D) D) (E (J 449 D) D)) D) D) (E (J 469 D) D)) D) D) D) D) (E (J 507 D) D)) (E (J 517 D) D)) D) D) (E (J 547 D) D)) D) (E (J 571 D) D)) (E (J 583 D) D)) D) (E (J 611 D) D)) D) D) D) D) D) (E (J 723 D) D)) D) D) D) D) D) (E (J 911 D) D)) (E (J 955 D) D)) D) (E (J 1061 D) D)) (E (J 1125 D) D)) D) D) D) D) (E (J 1665 D) D)) (E (J 1855 D) D)) D) D) (E (J 2889 D) D)) D) D) (E (J 7157 D) D)) D)) D)) D) (E (J 173 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) D) (E (J 359 D) D)) D) D) (E (J 365 D) D)) D) D) D) D) D) D) (E (J 385 D) D)) D) (E (J 391 D) D)) (E (J 393 D) D)) D) (E (J 399 D) D)) D) D) D) D) D) D) (E (J 427 D) D)) D) D) D) D) (E (J 449 D) D)) (E (J 455 D) D)) D) (E (J 465 D) D)) D) D) (E (J 483 D) D)) (E (J 489 D) D)) D) D) (E (J 511 D) D)) D) D) (E (J 535 D) D)) D) D) (E (J 563 D) D)) D) D) D) D) (E (J 621 D) D)) (E (J 635 D) D)) D) D) (E (J 681 D) D)) D) (E (J 717 D) D)) (E (J 737 D) D)) D) (E (J 783 D) D)) D) D) D) D) D) (E (J 977 D) D)) D) D) D) D) D) (E (J 1355 D) D)) (E (J 1455 D) D)) D) (E (J 1717 D) D)) (E (J 1891 D) D)) D) D) D) D) (E (J 4153 D) D)) (E (J 5575 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk167 : (State.search 425 558 103 3).Closed :=
  checkCertificate_sound cert_chunk167 _ (by decide +kernel)

end OddHighExponent
